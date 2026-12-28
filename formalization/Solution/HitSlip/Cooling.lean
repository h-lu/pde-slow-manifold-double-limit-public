module
public import Solution.LiftBounds.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential damping on the transported high label at a late time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}
variable {θ s₀ s₁ s₂ s₃ : ℝ} {c₃ : ℝ}

def cooling (p : Data) (e c : ℝ) := Real.exp (-(2*c*FoldManifolds.M p e))

theorem Propagates.cool (h : Propagates p n e g (par 0 w₀))
    (hy : w₀ ∈ ballN n p.r) (he : 0 < e)
    (ht : t ∈ Icc 0 (horizon p e)) (hl : 4*c/e ≤ t) :
    let v := g.lab (par 0 w₀) t
    v ∈ ballN n p.r ∧ low p e v = low p e w₀ ∧ ‖v-low p e v‖ ≤ cooling p e c*p.r := by
  let v := g.lab (par 0 w₀) t
  obtain ⟨hn,hv,hq,hx⟩ := h.2.2.1 t ht
  have ha : v ∈ ballN n p.r := ⟨hn,hv.trans_lt hy.2⟩
  have hb : 0 ≤ cooling p e c := (Real.exp_pos _).le
  refine ⟨ha,hq,?_⟩
  rw [← norm_ext]
  refine le_trans (norm_le_of_coords_mul hb ?_) (mul_le_mul_of_nonneg_left
    ((norm_high_le p e w₀).trans hy.2.le) hb)
  intro j
  change |high p e v j| ≤ cooling p e c * |high p e w₀ j|
  by_cases hj : J p e ≤ j ∧ keeps n j
  · have hh := (hx j hj.1 hj.2).2.1
    rw [par_fst,sub_zero] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _))
    have hu := μ_mono p ((Nat.sub_le (J p e) 1).trans hj.1)
    have hi := (div_le_iff₀ he).mp hl
    unfold FoldManifolds.M
    linarith only [mul_le_mul_of_nonneg_left hi (μ_nonneg p (J p e-1)),
      mul_le_mul_of_nonneg_left hu (mul_nonneg he.le ht.1)]
  rw [high_inactive ha hj,abs_zero]
  exact mul_nonneg hb (abs_nonneg _)

theorem Construction.active_value (h : Construction p n e A κ g)
    (hf : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hu : u ∈ ballN n (2*p.r)) (ht : t ∈ Icc 0 (horizon p e)) :
    g.ψ (par t (low p e u)) =
      meanPath p e t + rootPath p n e A κ (low p e u) t := by
  have hy := h.2 (par t u) ⟨ht,hu⟩
  have hz : ∑ j ∈ Finset.range (J p e), g.inc (par t u) j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hi := hy.increments j
    rwa [ite_eq_right (fun h => (Finset.mem_range.mp hj).not_ge h.1)] at hi
  rw [low,h.at_prefix hf.order hf.entry he.1 hu le_rfl ht,prefixPath,hz,add_zero,par_snd,
    h.1.bare hf he (low_mem hu _ _) (low_idem _ _ _) (observation_mem hf.order hf.entry he.1 ht)]
  rfl

end FoldManifolds
