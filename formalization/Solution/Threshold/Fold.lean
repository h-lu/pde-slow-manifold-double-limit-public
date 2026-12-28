module
public import Solution.Limits.Healthy
public import Solution.Spectral.Quadratic
public import Solution.Spectral.Maps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic fold displacement on the first mode
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {k : Critical} {d : Bounds} {Y a b : ℝ} {z : W}

theorem SectionGraph.lipschitz_G (h : SectionGraph p Y pde d k)
    (ha : |a| < d.A) (hb : |b| < d.V) (hz : ‖z‖ < d.Z) :
    ‖k.G (par a (vOf b z))‖ ≤ d.C*‖z‖ := by
  let f := fun w => par a (vOf b w)
  have hZ := (norm_nonneg _).trans_lt hz
  have hg : ∀ w ∈ ball (0:W) d.Z, Smooth3 d.C k.G (f w) :=
    fun w hw => h.bounds.fast w ⟨clip_pde _,mem_ball_zero_iff.mp hw⟩ _ ha _ hb
  have h₀ : k.G (f 0) = 0 := by
    obtain ⟨_,_,_,_,_,_,_,hp,_⟩ := h
    exact ((((hp _ (zero_mem_ballN _ hZ)).2.2 a ha).2.2.2.2 b hb).2.2.2.2.2.1) rfl
  have hd : ∀ w ∈ ball (0:W) d.Z, HasFDerivAt (k.G ∘ f)
      ((fderiv ℝ k.G (f w)).comp parFluctuation) w := fun w hw =>
    ((hg w hw).1.differentiableAt (by norm_num)).hasFDerivAt.comp w (base_parameter_deriv _ _ _)
  have hm : ‖(k.G ∘ f) z - (k.G ∘ f) 0‖ ≤ d.C * ‖z-0‖ := by
    refine (convex_ball (0:W) d.Z).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (fun w hw => (hd w hw).hasFDerivWithinAt) (fun w hw => ?_)
      (mem_ball_self hZ) (mem_ball_zero_iff.mpr hz)
    have he := (hg w hw).2 1 (by decide)
    rw [norm_iteratedFDeriv_one] at he
    exact ((fderiv ℝ k.G (f w)).opNorm_comp_le parFluctuation).trans
      ((mul_le_of_le_one_right (norm_nonneg _) parFluctuation_le).trans he)
  simpa only [Function.comp_apply,h₀,sub_zero] using hm

/-- At the minimizing mean, the graph invariance equation is elliptic on
every nonconstant row and the full mean equation vanishes. -/
theorem SectionGraph.fold_elliptic (h : SectionGraph p Y pde d k)
    (hz : ‖z‖ < d.Z) :
    let v := vOf (bf k z) z
    let u := surface k (k.af z) v
    u 0 = k.af z ∧ Elliptic p pde u v ∧
      |k.af z| + |bf k z| ≤ d.C*‖z‖^2 ∧
      ‖u‖ ≤ |k.af z| + d.C*‖z‖ ∧ ‖v‖ ≤ |bf k z| + ‖z‖ := by
  let a := k.af z
  let b := bf k z
  let v := vOf b z
  let y := k.G (par a v)
  have hz' : z ∈ ballN pde d.Z := ⟨clip_pde _, hz⟩
  have hp := h.2.2.2.2.2.2.2.1 z hz'
  have ha : |a| < d.A := hp.1
  have hb : |b| < d.V := (hp.2.2 _ ha).2.1
  obtain ⟨_,hΔ,_,hy,_,_,hr,he,hf,_⟩ := (hp.2.2 _ ha).2.2.2.2 _ hb
  have hm : F p k a v = 0 := he.mpr rfl
  refine ⟨?_,⟨?_,⟨P_pde _,P_pde _⟩,hr,?_⟩,hp.2.1,?_,?_⟩
  · change (flat a + y) 0 = a
    have hy' : y 0 = 0 := hy
    simp [hy']
  · have e : (fun j => μ p j * surface k a v j) = fun j => μ p j * y j := by
      funext j
      change μ p j * (flat a + y) j = _
      by_cases hj : j = 0
      · subst j; simp
      · simp [hj]
    unfold DomDelta
    rw [e]
    exact hΔ
  · intro j
    change μ p j * surface k a v j = force p pde 0 (pt (surface k a v) v) j
    rcases j with _|j
    · rw [μ_zero,zero_mul,force,ite_eq_left (show keeps pde 0 from Or.inl rfl)]
      exact hm.symm
    · have ht := hf _ (Nat.succ_pos j)
      change -μ p (j+1) * y (j+1) + force p pde 0 (pt (surface k a v) v) (j+1) =
        _ * F p k a v at ht
      rw [hm,mul_zero] at ht
      have hu : surface k a v (j+1) = y (j+1) := by
        change (flat a + y) (j+1) = _
        simp
      rw [hu]
      linarith
  · exact (norm_add_le _ _).trans (add_le_add (norm_flat a).le (h.lipschitz_G ha hb hz))
  · exact (norm_add_le _ _).trans (add_le_add (norm_flat b).le (norm_ext z).le)

def firstWeight (p : Data) := (q p 1)^((0-p.h)/2)
theorem firstWeight_pos (p : Data) : 0 < firstWeight p :=
  Real.rpow_pos_of_pos (q_pos _ _) _

def foldCost (p : Data) (d : Bounds) :=
  d.C + firstWeight p * (d.C + productScale p * (2*d.C)^2 +
    2 * (productScale p * (d.C+1)^2))

theorem foldCost_pos (p : Data) (d : Bounds) (hC : 0 < d.C) : 0 < foldCost p d := by
  unfold foldCost
  have ht := firstWeight_pos p
  have hs := productScale_nonneg p
  positivity

/-- The coefficient of the linear term is the exact first weight. The
quadratic error is uniform on the entire unit subball of the graph box. -/
theorem SectionGraph.fold_estimate (h : SectionGraph p Y pde d k)
    (hh : 1/2 < p.h) (hπ : p.L = Real.pi) (hf : p.R.f = (quadratic 2).f)
    (hz : ‖z‖ < d.Z) (hu : ‖z‖ ≤ 1) :
    let u := surface k (k.af z) (vOf (bf k z) z)
    ‖lower p 0 u‖ ≤ firstWeight p * ‖z‖ + foldCost p d * ‖z‖^2 := by
  let v := vOf (bf k z) z
  let u := surface k (k.af z) v
  have hw := firstWeight_pos p
  have hc := productScale_nonneg p
  have hC := h.2.1
  obtain ⟨hm,he,hab,ha,hb⟩ := h.fold_elliptic hz
  have ha₀ : |u 0| ≤ d.C*‖z‖^2 := by rw [hm]; linarith [abs_nonneg (bf k z)]
  have h₁ : ‖z‖^2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hC.le
  have hu' : ‖u‖ ≤ 2*d.C*‖z‖ := by
    change ‖u‖ ≤ _ at ha
    rw [hm] at ha₀
    linarith
  have hv' : ‖v‖ ≤ (d.C+1)*‖z‖ := by
    change ‖v‖ ≤ _ at hb
    linarith [abs_nonneg (k.af z)]
  have hq := quadratic_elliptic_bound p hh (hπ.symm ▸ Real.pi_pos) hπ hf he
  rw [Q_vOf,norm_ext] at hq
  have hb' : ‖u‖ ≤ ‖z‖ + (d.C + productScale p*(2*d.C)^2 +
      2*(productScale p*(d.C+1)^2))*‖z‖^2 := by
    have ht : ‖u‖ ≤ |u 0| + ‖z‖ + productScale p*‖u‖^2 + 2*(productScale p*‖v‖^2) := hq
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu' 2) hc,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv' 2) hc]
  have ht : ‖lower p 0 u‖ ≤ |u 0| + firstWeight p * ‖u‖ := lower_norm_mean p (by linarith) u
  change ‖lower p 0 u‖ ≤ _
  unfold foldCost
  linarith [mul_le_mul_of_nonneg_left hb' hw.le]

theorem first_lower (p : Data) (hh : 1/2 < p.h) (a b : ℝ) :
    firstWeight p * |a| ≤ ‖lower p 0 (vOf b (a • axis 0))‖ := by
  have he := coord_le (lower p 0 (vOf b (a • axis 0))) 1
  rw [lower_coord p (show 0 ≤ p.h by linarith),abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (q_pos p 1) _)] at he
  simpa [vOf,firstWeight] using he

theorem quadratic_mean (p : Data) (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hf : p.R.f = (quadratic 2).f) {u v : X} (h : Elliptic p pde u v) :
    v 0 = ‖lower p 0 u‖^2 - 2*‖lower p 0 v‖^2 := by
  have ht := h.2.2.2 0
  rw [μ_zero,zero_mul,force,ite_eq_left (show keeps pde 0 from .inl rfl),hf,
    quadratic_mode p hh hL,average_sq p hh hL,average_sq p hh hL] at ht
  linarith

theorem SectionGraph.fold_negative (h : SectionGraph p Y pde d k)
    (hh : 1/2 < p.h) (hπ : p.L = Real.pi) (hf : p.R.f = (quadratic 2).f)
    (hr : 0 < p.r) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, 0 < a → a ≤ r → bf k (a • axis 0) < 0 := by
  have hC := foldCost_pos p d h.2.1
  have hw := firstWeight_pos p
  have hZ : 0 < d.Z := by linarith [h.2.2.2.2.2.2.1]
  refine ⟨min (min (d.Z/2) 1) (firstWeight p / (3*foldCost p d)), by positivity,?_⟩
  intro a ha ha'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  let z := a • axis 0
  let v := vOf (bf k z) z
  let u := surface k (k.af z) v
  have hz : ‖z‖ = a := by simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  have hz' : ‖z‖ < d.Z := by linarith
  have hu : ‖lower p 0 u‖ ≤ firstWeight p * ‖z‖ + foldCost p d * ‖z‖^2 :=
    h.fold_estimate hh hπ hf hz' (hz.le.trans h₄)
  rw [hz] at hu
  have hu' : ‖lower p 0 u‖ ≤ 4/3*(firstWeight p*a) := by
    have he := (le_div_iff₀ (by positivity : 0 < 3*foldCost p d)).mp h₂
    linarith [mul_le_mul_of_nonneg_right he ha.le]
  have hv' : firstWeight p * a ≤ ‖lower p 0 v‖ := by
    simpa only [abs_of_pos ha] using first_lower p hh a (bf k z)
  have he : bf k z = ‖lower p 0 u‖^2 - 2*‖lower p 0 v‖^2 :=
    (vOf_zero_apply _ _).symm.trans (quadratic_mean p hh (hπ.symm ▸ Real.pi_pos) hf
      (h.fold_elliptic hz').2.1)
  change bf k z < 0
  rw [he]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hu' 2,
    pow_le_pow_left₀ (mul_pos hw ha).le hv' 2,sq_pos_of_pos (mul_pos hw ha)]

end FoldManifolds
