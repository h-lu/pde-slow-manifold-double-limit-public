module
public import Solution.Threshold.Contact
public import Solution.CenterTilt.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform elliptic identities on each retained fold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {k : Critical} {d : Bounds} {Y a b α t T R η δ C e : ℝ} {z w : W}
  {n m : ℕ} {S : Family}

theorem SectionGraph.lipschitz_retained (h : SectionGraph p Y n d k)
    (ha : |a| < d.A) (hb : |b| < d.V) (hz : z ∈ ballN n d.Z) :
    ‖k.G (par a (vOf b z))‖ ≤ d.C*‖z‖ := by
  let f := fun w => par a (vOf b (clip n w))
  have hZ := (norm_nonneg _).trans_lt hz.2
  have hg : ∀ w ∈ ball (0:W) d.Z, Smooth3 d.C k.G (f w) :=
    fun w hw => h.bounds.fast _ (clip_mem_ballN n (mem_ball_zero_iff.mp hw)) _ ha _ hb
  have h₀ : k.G (f 0) = 0 := by
    unfold f
    rw [clip_zero]
    obtain ⟨_,_,_,_,_,_,_,hp,_⟩ := h
    exact ((((hp _ (zero_mem_ballN _ hZ)).2.2 a ha).2.2.2.2 b hb).2.2.2.2.2.1) rfl
  have hd : ∀ w ∈ ball (0:W) d.Z, HasFDerivAt (k.G ∘ f)
      ((fderiv ℝ k.G (f w)).comp (parFluctuation.comp (clipCL n))) w := fun w hw =>
    ((hg w hw).1.differentiableAt (by norm_num)).hasFDerivAt.comp w ((base_parameter_deriv a b _).comp w (clipCL n).hasFDerivAt)
  have hm : ‖(k.G ∘ f) z - (k.G ∘ f) 0‖ ≤ d.C * ‖z-0‖ := by
    refine (convex_ball (0:W) d.Z).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (fun w hw => (hd w hw).hasFDerivWithinAt) (fun w hw => ?_)
      (mem_ball_self hZ) (mem_ball_zero_iff.mpr hz.2)
    have he := (hg w hw).2 1 (by decide)
    rw [norm_iteratedFDeriv_one] at he
    exact ((fderiv ℝ k.G (f w)).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (le_trans
        (parFluctuation.opNorm_comp_le _) ((mul_le_of_le_one_right (norm_nonneg _)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
            rw [one_mul]; exact norm_clip_le _ _)).trans parFluctuation_le))).trans he)
  rw [Function.comp_apply,Function.comp_apply,h₀,sub_zero,sub_zero] at hm
  simpa only [f,hz.1] using hm

/-- At the minimizing mean, the graph invariance equation is elliptic on
every nonconstant row and the full mean equation vanishes. -/
theorem SectionGraph.retained_fold (h : SectionGraph p Y n d k)
    (hz : z ∈ ballN n d.Z) :
    let v := vOf (bf k z) z
    let u := surface k (k.af z) v
    u 0 = k.af z ∧ Elliptic p n u v ∧
      |k.af z| + |bf k z| ≤ d.C*‖z‖^2 ∧
      ‖u‖ ≤ |k.af z| + d.C*‖z‖ ∧ ‖v‖ ≤ |bf k z| + ‖z‖ := by
  let a := k.af z
  let b := bf k z
  let v := vOf b z
  let y := k.G (par a v)
  have hp := h.2.2.2.2.2.2.2.1 z hz
  have ha : |a| < d.A := hp.1
  have hb : |b| < d.V := (hp.2.2 _ ha).2.1
  obtain ⟨_,hΔ,hP,hy,_,_,hr,he,hf,_⟩ := (hp.2.2 _ ha).2.2.2.2 _ hb
  have hm : F p k a v = 0 := he.mpr rfl
  refine ⟨?_,⟨?_,⟨?_,?_⟩,hr,?_⟩,hp.2.1,?_,?_⟩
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
  · change P n (flat a + y) = flat a + y
    change P n y = y at hP
    rw [P_add,P_flat,hP]
  · change P n (flat b + ext z) = flat b + ext z
    rw [P_add,P_flat,← ext_clip,hz.1]
  · intro j
    change μ p j * surface k a v j = force p n 0 (pt (surface k a v) v) j
    rcases j with _|j
    · rw [μ_zero,zero_mul,force,ite_eq_left (show keeps n 0 from by cases n <;> simp [keeps,pde])]
      exact hm.symm
    · have ht := hf _ (Nat.succ_pos j)
      change -μ p (j+1) * y (j+1) + force p n 0 (pt (surface k a v) v) (j+1) =
        _ * F p k a v at ht
      rw [hm,mul_zero] at ht
      have hu : surface k a v (j+1) = y (j+1) := by
        change (flat a + y) (j+1) = _
        simp
      rw [hu]
      linarith
  · exact (norm_add_le _ _).trans (add_le_add (norm_flat a).le (h.lipschitz_retained ha hb hz))
  · exact (norm_add_le _ _).trans (add_le_add (norm_flat b).le (norm_ext z).le)


end FoldManifolds
