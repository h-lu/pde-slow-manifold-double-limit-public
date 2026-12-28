module
public import Solution.HighColumns.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interior modulus of the velocity of a starting path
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

def lateSize (p : Data) (l : ℕ) (b C δ e : ℝ) :=
  2*flowCost p l b C e * ((δ/2+p.d) + stepLength p e *
      (2*forceBound p l b C + stepLength p e*timeLip p l b C))

def lateMove (p : Data) (l : ℕ) (b C δ e : ℝ) :=
  2*lateSize p l b C δ e + 4*(timeLip p l b C + forceLip p l b C*lateSize p l b C δ e)

theorem Moderate.motion (h : ForceJets p l K b C M) (hB : 1 ≤ p.B) (δ : ℝ) :
    Moderate p (lateMove p l b C δ) := by
  have ht := entry_frequency hB
  have hh : Moderate p (stepLength p) := ht.length h
  have hc : Moderate p (lateSize p l b C δ) :=
    ((Moderate.const hB 2).mul (ht.flow h)).mul ((Moderate.const hB (δ/2+p.d)).plus
      (hh.mul ((Moderate.const hB (2*forceBound p l b C)).plus
        (hh.mul (Moderate.const hB (timeLip p l b C))) hB)) hB)
  exact ((Moderate.const hB 2).mul hc).plus ((Moderate.const hB 4).mul
    ((Moderate.const hB _).plus ((Moderate.const hB _).mul hc) hB)) hB

def LateVariation (p : Data) (e D₀ : ℝ) (Z : Path) :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ t s : ℝ, 3/4 ≤ min t s → max t s ≤ last p e →
    |s-t| ≤ a^2 → ‖Z s-Z t‖ ≤ D₀*a

theorem LowStart.velocity (h : LowStart p n e A κ u Y) (g : ForceJets p l K b C M)
    (hd : RootDomain p δ) :
    ∃ Z, TimeCurve (past p e) (last p e) Y Z ∧ LateVariation p e (lateMove p l b C δ e) Z := by
  obtain ⟨Z,hz,h₀⟩ := g.variation h.ep h.evolution.continuous n 1 (seedSpeed p n e A κ u)
  have hh : Compatible p e (Y (past p e)) (evalForce p n e Y (past p e)) (Z (past p e)) := by
    rw [h₀,evalForce,h.seed_at]
    exact seed_compatible h.branch h.room h.finite A
  refine ⟨Z,g.velocity h.ep h.unit h.evolution hz hh,?_⟩
  have hL (r : ℝ) (hr : r ∈ Icc (1/2) (last p e)) : ‖Z r‖ ≤ lateSize p l b C δ e := by
    have ht := Icc_subset_Icc_left (show past p e ≤ 1/2 by
      linarith [(past_bounds p g.order e).2]) hr
    refine (g.late h.ep h.unit h.evolution hz hh ht hr.1).trans ?_
    rw [h.seed_at]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (hd.seed_size h.branch h.room h.scalar) _)
      (mul_nonneg zero_le_two (flowCost_pos _ _ _ _ _).le)
  intro a ha t s ht hs hd'
  have h₁ : 1/2 ≤ min t s-a := by linarith [ha.2]
  have h₂ := (min_le_max : min t s ≤ max t s).trans hs
  have h₃ := (sub_le_self _ ha.1.le).trans h₂
  have h₄ : past p e ≤ min t s-a := by linarith [(past_bounds p g.order e).2]
  refine Evolution.interior hz h.ep.1.le ⟨ha.1,by linarith [ha.2]⟩ h₄ hs hd'
    (hL _ ⟨h₁,h₃⟩) ?_
  intro r hr
  exact (g.time_jac h.ep h.unit (Icc_subset_Icc h₄ hs hr) n _ _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hL _ (Icc_subset_Icc h₁ hs hr))
      g.lip_nonneg) _)

end FoldManifolds
