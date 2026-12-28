module
public import Solution.History.OperatorJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear history equations and a priori estimates with a prescribed residual
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {σ α β L M N B : ℝ} {b c : Phase}
  {u v f g : History} {A T : ℝ → Phase →L[ℝ] Phase}

theorem HasGrowth.add (hu : HasGrowth α u) (hv : HasGrowth α v) : HasGrowth α (u+v) :=
  ⟨_,hu.choose_spec.add hv.choose_spec⟩

theorem HasGrowth.sub (hu : HasGrowth α u) (hv : HasGrowth α v) : HasGrowth α (u-v) :=
  ⟨_,hu.choose_spec.sub hv.choose_spec⟩

theorem HasGrowth.smul (hu : HasGrowth α u) (r : ℝ) : HasGrowth α (r • u) :=
  ⟨_,hu.choose_spec.smul _⟩

def histApply (A : ℝ → Phase →L[ℝ] Phase) (u : History) : History := fun t => A t (u t)

theorem HistBound.act (hA : HistBound 0 L A) (hu : HistBound α M u) :
    HistBound α (L*M) (histApply A u) := by
  simpa only [zero_add] using! hA.apply hu

theorem HasGrowth.act (hu : HasGrowth α u) (hA : HistBound 0 L A) :
    HasGrowth α (histApply A u) := ⟨_,hA.act hu.choose_spec⟩

def histSolve (p : Data) (b : Phase) (f : History) := (fun _ : ℝ => b) + historyIntegral p f

structure HistoryEq (p : Data) (α : ℝ) (b : Phase) (f u : History) : Prop where
  sol : HasGrowth α u
  rhs : HasGrowth α f
  eqn : histSolve p b f = u

def linearCost (σ L B N : ℝ) := (B + N/σ)/(1-L/σ)

theorem linearCost_mul (σ L B N r : ℝ) :
    linearCost σ L (B*r) (N*r) = linearCost σ L B N * r := by
  unfold linearCost; ring

theorem linearCost_nonneg (hσ : 0 < σ) (hl : L < σ) (hb : 0 ≤ B) (hn : 0 ≤ N) :
    0 ≤ linearCost σ L B N :=
  div_nonneg (add_nonneg hb (div_nonneg hn hσ.le)) (sub_nonneg.mpr ((div_lt_one hσ).mpr hl).le)

namespace HistoryEq
variable (h : HistoryEq p α b f u)
include h

theorem mono (ha : α ≤ β) : HistoryEq p β b f u :=
  ⟨h.sol.mono ha,h.rhs.mono ha,h.eqn⟩

theorem sub (ha : α < μ p 1) (hg : HistoryEq p α c g v) :
    HistoryEq p α (b-c) (f-g) (u-v) := by
  refine ⟨h.sol.sub hg.sol,h.rhs.sub hg.rhs,?_⟩
  rw [← h.eqn,← hg.eqn,histSolve,histSolve,histSolve,add_sub_add_comm,
    historyIntegral_sub ha h.rhs.choose_spec hg.rhs.choose_spec]; rfl

theorem smul (r : ℝ) : HistoryEq p α (r • b) (r • f) (r • u) := by
  refine ⟨h.sol.smul _,h.rhs.smul _,?_⟩
  rw [← h.eqn,histSolve,histSolve,smul_add,historyIntegral_smul]; rfl

theorem bound (hw : WeightGap p σ α) (hl : L < σ) (hb : ‖b‖ ≤ B)
    (hf : ∀ C, HistBound α C u → HistBound α (L*C+N) f) :
    HistBound α (linearCost σ L B N) u := by
  apply h.sol.choose_spec.absorb ((div_lt_one hw.pos).mpr hl)
  intro C hu
  rw [← h.eqn,histSolve]
  exact (((HistBound.const hw.alpha_pos.le b).mono le_rfl hb).add
    (hw.integral_bound (hf C hu))).mono le_rfl (le_of_eq (by ring))

theorem estimate (hw : WeightGap p σ α) (hl : L < σ) (hb : ‖b‖ ≤ B)
    (hA : HistBound 0 L A) (hf : HistBound α N (f-histApply A u)) :
    HistBound α (linearCost σ L B N) u := by
  refine h.bound hw hl hb (fun C hu => ?_)
  simpa only [add_sub_cancel] using (hA.act hu).add hf

end HistoryEq

end FoldManifolds
