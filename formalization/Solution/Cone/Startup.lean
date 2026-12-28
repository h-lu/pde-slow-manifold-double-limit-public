module
public import Solution.Cone.Entrance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform selection of the initial relaxation parameters
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

def velDamp (p : Data) := -pb p/2
def velCap (p : Data) (l : ℕ) (b C a : ℝ) :=
  |speedCeil p l b C a*‖firstWeights p‖|+baseSlope p+1

theorem Sections.damping (q : Sections p) : 0 < velDamp p := half_pos (neg_pos.mpr q.2.2.2.2.1)

theorem Sections.cap (q : Sections p) : 0 < velCap p l b C a :=
  add_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) q.slope) one_pos

structure VelStartup (p : Data) (l : ℕ) (b C a D₀ r H e : ℝ) : Prop where
  sections : Sections p
  rate : 0 < e
  pos : 0 < H
  time : 0 < a
  small : e ≤ p.b
  near : e ≤ D₀
  perturb : startError p l b C a D₀ r ≤ velDamp p
  margin : startError p l b C a D₀ r*(baseSlope p+1) ≤ velDamp p*(H/2)
  transient : ∀ t, a ≤ e*t → velCap p l b C a*Real.exp (-velDamp p*t) < H/2*e

theorem ForceJets.startup (h : ForceJets p l K b C M) (q : Sections p) (hH : 0 < H) :
    ∀ᶠ D₀ in 𝓝[>] (0:ℝ), ∀ a > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      VelStartup p l b C a D₀ r H e := by
  have hp := q.damping
  have hm := mul_pos hp (half_pos hH)
  have hl : Tendsto (fun r : ℝ => slopeCost p l b C*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (slopeCost p l b C)
  filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds hp),
    (hl.mul_const (baseSlope p+1)).eventually (gt_mem_nhds (by simpa using hm))] with D₀ hD h₁ h₂
  intro a ha
  have hv : Tendsto (startError p l b C a D₀) (𝓝[>] 0) (𝓝 (slopeCost p l b C*D₀)) := by
    simpa [startError] using! ((h.speed_limit ha).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (compositionLip p b C l)
      |>.const_add (slopeCost p l b C*D₀)
  filter_upwards [hv.eventually (eventually_le_nhds h₁),
    (hv.mul_const (baseSlope p+1)).eventually (eventually_le_nhds h₂)] with r h₃ h₄
  filter_upwards [Ioc_mem_nhdsGT q.1,Ioc_mem_nhdsGT (show 0 < D₀ from hD),
    decay_after_age ha hp (q.cap (l := l) (b := b) (C := C) (a := a)).le (half_pos hH)]
    with e he he' h₅ using ⟨q,he.1,hH,ha,he.2,he'.2,h₃,h₄,h₅⟩

theorem MovingFields.cap (m : MovingFields p n l K b C e u r a Y)
    (h : ForceJets p l K b C M) (q : Sections p) (ht : t ∈ Icc (2*a/e) u) :
    ‖startVel p n e Y t‖ < velCap p l b C a := by
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_flat,abs_of_pos (mul_pos m.rate q.slope),velCap]
  exact lt_add_of_le_of_pos (add_le_add (((m.fast_curve h (ht.1.trans ht.2)).2 _ ht).trans
    (le_abs_self _)) (mul_le_of_le_one_left q.slope.le m.parameter)) one_pos


theorem MovingFields.relaxed (m : MovingFields p n l K b C e u r a Y)
    (h : ForceJets p l K b C M) (q : VelStartup p l b C a D₀ r H e)
    (ht : t ∈ Icc (3*a/e) u)
    (hr : ∀ s ∈ Icc 0 t, ‖Y s-flatPair (ub p) p.b‖ ≤ D₀) :
    ‖startVel p n e Y t‖ < H*e := by
  have h₂ : 2*a/e ≤ t := (div_le_div_of_nonneg_right (by linarith [m.age] : 2*a ≤ 3*a)
    m.rate.le).trans ht.1
  have hu := h₂.trans ht.2
  have hd := q.sections.damping
  let z := 2*a/e
  have hi : a ≤ e*(t-z) := by
    rw [mul_sub,show e*z = 2*a from mul_div_cancel₀ _ m.rate.ne']
    linarith only [(div_le_iff₀ m.rate).mp ht.1]
  have hf : Diffusion (μ p) z t (fastVelocity p n e Y)
      (speedLoad h n e Y (fullSpeed p n e Y)) :=
    (m.motion h hu).speed.restrict le_rfl h₂ ht.2
  have hg := (hf.offset (e*baseSlope p)).shift_rate (-pb p)
  have hx (j : ℕ) : 2*velDamp p ≤ μ p j + -pb p := by
    unfold velDamp; linarith [μ_nonneg p j]
  have ha := q.transient _ hi
  refine lt_trans (hg.relax hd hx (m.cap h q.sections (left_mem_Icc.mpr hu))
    (mul_pos (half_pos q.pos) q.rate).le ?_ (right_mem_Icc.mpr h₂)) ?_
  case refine_2 => linarith only [ha]
  intro s hs
  have hs' : s ∈ Icc z u := Icc_subset_Icc_right ht.2 hs
  have hh := m.start_load h q.sections q.small q.near hs' (hr _ ⟨(m.inclusion hs').1,hs.2⟩)
  refine hh.trans ?_
  change _ ≤ velDamp p*‖startVel p n e Y s‖+_
  linarith only [mul_le_mul_of_nonneg_right q.perturb (norm_nonneg (startVel p n e Y s)),
    mul_le_mul_of_nonneg_right q.margin m.rate.le]

theorem Sections.into_cone (q : Sections p) (he : 0 < e) (hd : d ∈ Ioc 0 1)
    (hc : 0 < c) (hc' : 2*c ≤ baseSlope p)
    (hx : ‖x-flat (e*baseSlope p)‖ < c*d*e) :
    InCone (c*e) d x ∧ ‖x‖ ≤ 2*baseSlope p*e := by
  have hi := (coord_le _ 0).trans_lt hx
  simp only [lp.coeFn_sub,Pi.sub_apply,flat_apply,ite_true] at hi
  have hj := (norm_Q_le _).trans_lt hx
  rw [Q_sub,Q_flat,sub_zero] at hj
  have hk := norm_le_norm_sub_add x (flat (e*baseSlope p))
  rw [norm_flat,abs_of_pos (mul_pos he q.slope)] at hk
  have hh : c*d*e ≤ c*e := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc.le hd.2) he.le
  have hl := mul_le_mul_of_nonneg_right hc' he.le
  have hy : c*e < x 0 := by linarith [(abs_lt.mp hi).1]
  exact ⟨⟨hy,by linarith only [hj,mul_lt_mul_of_pos_left hy hd.1]⟩,
    by linarith only [hk,hx,hh,hl,mul_pos hc he]⟩


end FoldManifolds
