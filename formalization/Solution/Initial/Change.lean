module
public import Solution.Initial.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small motion near the elliptic locus in the weakest observation norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

def weakFast (p : Data) (w : E) := lower p (-p.h) w.fst
def weakInput (p : Data) (e : ℝ) (w : E) := lower p (-p.h) (composeX p p.R.f e w)
def weakResidual (p : Data) (e : ℝ) (w : E) := defect p (weakFast p w) (weakInput p e w)

theorem ForceJets.weak_input (m : ForceJets p l K b C M) (he : e ∈ Icc 0 p.b)
    (hw : w ∈ fieldRegion K b e) (hv : w' ∈ fieldRegion K b 0) :
    ‖weakInput p e w-weakInput p 0 w'‖ ≤
      compositionBound p b C l*e + compositionLip p b C l*‖obs p (-p.h) (w-w')‖ := by
  have ht : -p.h ≤ p.h := by linarith [m.order]
  have hi := m.parameter_bound m.budget.scalar.1 (m.erase_e hw) he
  refine (norm_sub_le_norm_sub_add_norm_sub _ (weakInput p 0 w) _).trans (add_le_add ?_ ?_)
  · rw [weakInput,weakInput,← lower_sub p ht]
    exact (norm_lower_le _ ht _).trans hi
  rw [weakInput,weakInput,← lower_sub p ht]
  exact composeX_lower m.order m.length m.alg m.budget.scalar.1 m.jets ⟨le_rfl,ht⟩ (m.erase_e hw) hv

theorem ForceJets.weak_near (m : ForceJets p l K b C M) (he : e ∈ Icc 0 p.b)
    (hw : w ∈ fieldRegion K b e) (hv : w' ∈ fieldRegion K b 0)
    (hh : Elliptic p pde w'.fst w'.snd) (hδ : ‖obs p (-p.h) (w-w')‖ ≤ δ) :
    ‖weakResidual p e w‖ ≤ compositionBound p b C l*e + (2+compositionLip p b C l)*δ := by
  have ht : -p.h ≤ p.h := by linarith [m.order]
  have hi : weakResidual p 0 w' = 0 := hh.defect_zero ht
  have hx : ‖weakFast p w-weakFast p w'‖ ≤ δ := by
    rw [weakFast,weakFast,← lower_sub p ht]
    exact (observed_components _ _ _ _).1.trans hδ
  rw [← sub_zero (weakResidual p e w),← hi,weakResidual,weakResidual,defect_sub]
  refine (defect_bound p _ _).trans ?_
  linarith only [hx,m.weak_input he hw hv,mul_le_mul_of_nonneg_left hδ
    (compositionLip_nonneg p b C l)]

structure Quiet (p : Data) (K b e δ : ℝ) (Y : Path) : Prop where
  rate : e ∈ Icc 0 p.b
  region : ∀ t ∈ Icc 0 1, Y t ∈ fieldRegion K b e
  fast : Diffusion (μ p) 0 1 (fastPath Y) (fastInput p pde e ∘ Y)
  residual : ∀ t ∈ Icc 0 1, ‖weakResidual p e (Y t)‖ ≤ δ

namespace Quiet
variable (h : Quiet p K b e δ Y)
include h

theorem change (hh : 1/2 < p.h) (ht : t ∈ Icc 0 1) :
    ‖resolvent p (weakFast p (Y t)-weakFast p (Y 0))‖ ≤ δ ∧
      ‖defect p (weakFast p (Y t)-weakFast p (Y 0))
        (weakInput p e (Y t)-weakInput p e (Y 0))‖ ≤ 2*δ := by
  constructor
  · have hs : -p.h ≤ p.h := by linarith
    rw [weakFast,weakFast,← lower_sub p hs]
    exact h.fast.resolvent_move hs ht (fun r hr => by
      rw [Function.comp_apply,fastInput,P_pde]
      exact h.residual r hr)
  rw [← defect_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.residual _ ht) (h.residual 0 (by norm_num)))

theorem movement (m : ForceJets p l K b C M) (ht : t ∈ Icc 0 1)
    (hu : ‖lower p (-p.h) ((Y t).snd-(Y 0).snd)‖ ≤ A)
    (hT : compositionLip p b C l+1 ≤ T/2) :
    T/2*‖weakFast p (Y t)-weakFast p (Y 0)‖ ≤
      (T^2+2*T)*δ+compositionLip p b C l*A := by
  obtain ⟨hi,hj⟩ := h.change m.order ht
  have hl := compositionLip_nonneg p b C l
  have hs : -p.h ≤ p.h := by linarith [m.order]
  refine defect_controls (by linarith) hi hj ?_ hT
  rw [weakInput,weakInput,← lower_sub p hs,weakFast,weakFast,← lower_sub p hs]
  exact (composeX_lower m.order m.length m.alg m.budget.scalar.1 m.jets ⟨le_rfl,hs⟩
    (h.region t ht) (h.region 0 (by norm_num))).trans
    (mul_le_mul_of_nonneg_left ((observed_sum _ _ _ _).trans (add_le_add le_rfl hu)) hl)

theorem sample (m : ForceJets p l K b C M) (ht : t ∈ Icc 0 1)
    (hw : w ∈ fieldRegion K b 0) (hw' : w.fst = (Y 0).fst) (hh : ‖(Y t).snd-w.snd‖ ≤ A) :
    ‖resolvent p (weakInput p e (Y 0)-weakInput p 0 w)‖ ≤
      3*δ+compositionBound p b C l*e+compositionLip p b C l*A+
        (1+compositionLip p b C l)*‖weakFast p (Y t)-weakFast p (Y 0)‖ := by
  obtain ⟨hi,hj⟩ := h.change m.order ht
  have ht' := defect_force hi hj
  rw [map_sub,norm_sub_rev] at ht'
  have hs : -p.h ≤ p.h := by linarith [m.order]
  have hn := (observed_sum p (-p.h) (Y t) w).trans (add_le_add le_rfl
    ((norm_lower_le _ hs _).trans hh))
  rw [hw',lower_sub p hs] at hn
  have hv := (resolvent_norm p _).trans ((m.weak_input h.rate (h.region _ ht) hw).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (compositionLip_nonneg _ _ _ _))))
  rw [map_sub] at hv ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (resolvent p (weakInput p e (Y t))) _).trans ?_
  unfold weakFast at *
  linarith only [ht',hv]

end Quiet

end FoldManifolds
