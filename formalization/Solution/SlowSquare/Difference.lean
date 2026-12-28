module
public import Solution.SlowSquare.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear and nonlinear slow perturbations at all observation orders
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}

def slowPotential (p : Data) (e : ℝ) (x y : ℝ → X) (t : ℝ) :=
  restoreSlow p e x t + restoreSlow p e y t

def slowAction (p : Data) (n : ℕ) (a : ℝ) (G y : ℝ → X) (t : ℝ) :=
  slowProduct p n a (G t) (y t)

structure SlowLinear (p : Data) (n : ℕ) (e a l u : ℝ) (G x : ℝ → X) : Prop where
  ode : Diffusion (slowRate p e) l u x (slowAction p n a G x)
  bound : ∀ t ∈ Icc l u, ‖G t‖ ≤ 2*slowWidth p

theorem SlowBranch.coeff (hx : SlowBranch p n e a l u x) (hy : SlowBranch p n e a l u y)
    (ht : t ∈ Icc l u) : ‖slowPotential p e x y t‖ ≤ 2*slowWidth p := by
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx.bound _ ht) (hy.bound _ ht))

theorem SlowBranch.change (hx : SlowBranch p n e a l u x) (hy : SlowBranch p n e a l u y)
    (h : SlowBox p e a) : SlowLinear p n e a l u (slowPotential p e x y) (x-y) := by
  refine ⟨(hx.ode.sub hy.ode).congr (fun _ _ => rfl) ?_,fun _ ht => hx.coeff hy ht⟩
  intro t _
  simp only [Pi.sub_apply,feedback,slowAction,slowPotential,slowProduct_diff h.hh h.hL,
    restoreSlow,add_sub_add_left_eq_sub]

theorem Diffusion.small_load (h : Diffusion ν l u x f) (hn : ∀ j, 0 ≤ ν j)
    (ha : 0 ≤ a) (hk : a*(u-l) ≤ 1/4) (hf : ∀ t ∈ Icc l u, ‖f t‖ ≤ a*‖x t‖) (ht : t ∈ Icc l u) :
    ‖x t‖ ≤ 2*‖x l‖ ∧
    ‖x t - fieldHeat ν (t-l) (x l)‖ ≤ 2*(a*(u-l))*‖x l‖ := by
  have hb (s : ℝ) (hs : s ∈ Icc l u) : ‖x s‖ ≤ 2*‖x l‖ := by
    simpa [edgeNorm_forward] using h.absorb_rows (S := fun _ => False)
      ⟨fun _ hj => hj.elim,fun k _ => hn k⟩ ha hk (Area.constant le_rfl l u (a := 0))
        (fun t ht => by simpa using hf t ht) s hs
  refine ⟨hb _ ht,?_⟩
  have hc := (Area.constant (show 0 ≤ a*(2*‖x l‖) by positivity) l u)
  rw [h.integral hn ht,add_sub_cancel_left]
  refine (hc.vector (left_mem_Icc.mpr h.order) ht ?_).trans_eq (by ring)
  rw [uIcc_of_le ht.1]
  intro r hr
  have hh := Icc_subset_Icc_right ht.2 hr
  exact (show ‖fieldHeat ν (t-r) (f r)‖ ≤ ‖f r‖ by
    simpa using fieldHeat_decay le_rfl hn (sub_nonneg.mpr hr.2) (f r)).trans
    ((hf r hh).trans (mul_le_mul_of_nonneg_left (hb r hh) ha))

namespace SlowLinear
variable (g₀ : SlowLinear p n e a l u G x) (h : SlowBox p e a)
include g₀ h

theorem load (hi : i ∈ Icc (-p.h) p.h) (ht : t ∈ Icc l u) :
    ‖lower p i (slowAction p n a G x t)‖ ≤ feedbackLip p a * ‖lower p i (x t)‖ :=
  (slowProduct_lower h.hh h.hL h.ha hi _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g₀.bound t ht)
      (mul_nonneg h.ha (productScale_nonneg _))) (norm_nonneg _))

theorem strong (ht : t ∈ Icc l u) :
    ‖slowAction p n a G x t‖ ≤ feedbackLip p a*‖x t‖ := by
  simpa using g₀.load h (i := p.h) ⟨by linarith [h.hh],le_rfl⟩ ht

theorem approx (hl : past p e ≤ l) (hu : u ≤ last p e) (hi : i ∈ Icc (-p.h) p.h)
    (ht : t ∈ Icc l u) :
    ‖lower p i (x t)‖ ≤ 2*‖lower p i (x l)‖ ∧
    ‖lower p i (x t) - fieldHeat (slowRate p e) (t-l) (lower p i (x l))‖ ≤
      2*(feedbackLip p a*(u-l))*‖lower p i (x l)‖ :=
  (g₀.ode.observe hi.2).small_load (slowRate_nonneg p h.he.1.le) h.lip
    (h.absorb hl hu) (fun _ hs => g₀.load h hi hs) ht

theorem uniform (hl : past p e ≤ l) (hu : u ≤ last p e) (ht : t ∈ Icc l u) :
    ‖x t‖ ≤ 2*‖x l‖ :=
  (g₀.ode.small_load (slowRate_nonneg p h.he.1.le) h.lip
    (h.absorb hl hu) (fun _ hs => g₀.strong h hs) ht).1

end SlowLinear

end FoldManifolds

