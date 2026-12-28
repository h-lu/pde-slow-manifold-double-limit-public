module
public import Solution.Damped.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combining time and label columns after transport
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {O U Λ Q₀ d₀ C₀ : ℝ}

theorem BandRecovery.relative_span (q : BandRecovery p l n K b C M e H N E₀ δ S)
    {D₀ : ℝ} (hb : StartingCut p e (forceLip p l b C) D₀) (hx : x ∈ strip (horizon p e) (2*p.r))
    (ht : 1 ≤ x.fst) (hm : ∀ j ≥ J p e, barrierRate p (forceLip p l b C) ≤ bandWidth p e j)
    (hw : bandFactor p e (barrierRate p (forceLip p l b C))*‖activeHigh p n e x‖ ≤ 2*p.r)
    (h₀ : 1 ≤ E₀)
    (hp : E₀ * (2*rowSumCost p*N^36 * logLoss p (J p e)) ≤ e^10)
    (hc : E₀ * logLoss p (J p e) ≤ e^10) :
    RelativeSpan (baseColumn p n e (S.m e n) x) (fderiv ℝ (lift n (S.m e n).ψ) x) (4*e^9) := by
  have ht₀ := (q.tail.ambient q.cost hx (le_refl (J p e))).1 ht
  rw [mul_assoc] at ht₀
  have hx := jetDomain_mem q.force.order q.force.entry q.epos hx
  intro u
  let v := par u.fst (activeLow p n e u.snd)
  have hv : activeLow p n e v.snd = v.snd := activeLow_twice _ _ _ _
  refine ⟨v,?_⟩
  rw [q.from_base hx hv,← baseColumn_project q.base.smooth hx u,add_sub_cancel_left]
  refine combine_columns v ⟨q.chain.parameter.1,q.chain.initial.parameter.2.trans (by norm_num)⟩
    h₀ (q.base_mean hx v) (q.base_time hx ht)
    ((show _ ≤ E₀ * logLoss p (J p e) from ht₀).trans hc) ?_
  rw [baseColumn_label]
  exact (mul_le_mul_of_nonneg_left (q.relative hb hx hm hw (activeLow_high _ _ _ u.snd))
    (zero_le_one.trans h₀)).trans (by
      simp only [← mul_assoc] at hp ⊢
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))


end FoldManifolds
