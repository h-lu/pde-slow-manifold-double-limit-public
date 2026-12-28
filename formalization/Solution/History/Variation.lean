module
public import Solution.History.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Solving the variational equation in each admissible weight
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {σ α β L M N B : ℝ} {b c : Phase}
  {u v f g : History} {A T : ℝ → Phase →L[ℝ] Phase}

def Variation (p : Data) (α : ℝ) (A : ℝ → Phase →L[ℝ] Phase)
    (b : Phase) (f u : History) := HistoryEq p α b (histApply A u + f) u

theorem variation_exists (hw : WeightGap p σ α) (hl : L < σ) (hA : HistBound 0 L A)
    (b : Phase) (hf : HasGrowth α f) : ∃ u, Variation p α A b f u := by
  let R := fun u => histApply A u + f
  let Φ := fun u => histSolve p b (R u)
  have hg (w : History) (h : HasGrowth α w) : HasGrowth α (R w) := (h.act hA).add hf
  have hq : L/σ ∈ Ico 0 1 :=
    ⟨div_nonneg hA.nonneg hw.pos.le,(div_lt_one hw.pos).mpr hl⟩
  have ht (w) (h : HasGrowth α w) (_ : Stays univ w) : HasGrowth α (Φ w) ∧ Stays univ (Φ w) :=
    ⟨⟨_,(HistBound.const hw.alpha_pos.le b).add
      (hw.integral_bound (hg w h).choose_spec)⟩, fun _ => mem_univ _⟩
  have hd (u v) (hu : HasGrowth α u) (_ : Stays univ u) (hv : HasGrowth α v)
      (_ : Stays univ v) (C : ℝ) (hh : HistBound α C (u-v)) :
      HistBound α (L/σ*C) (Φ u-Φ v) := by
    unfold Φ histSolve
    rw [add_sub_add_left_eq_sub,← historyIntegral_sub hw.alpha_lt (hg _ hu).choose_spec
      (hg _ hv).choose_spec,div_mul_eq_mul_div,show R u - R v = histApply A (u-v) by
        ext1 t; simp [R,histApply]]
    exact hw.integral_bound (hA.act hh)
  obtain ⟨u,hu,_,he⟩ := history_fixed isClosed_univ (mem_univ _) hq ht hd
  exact ⟨u,hu,hg _ hu,he⟩

namespace Variation
variable (h : Variation p α A b f u)
include h

theorem sol : HasGrowth α u := HistoryEq.sol h

theorem mono (ha : α ≤ β) : Variation p β A b f u := HistoryEq.mono h ha

theorem diff (ha : α < μ p 1) (hg : Variation p α T c g v) :
    Variation p α T (b-c) (histApply (A-T) u + (f-g)) (u-v) := by
  have he : histApply A u + f - (histApply T v + g) =
      histApply T (u-v) + (histApply (A-T) u + (f-g)) := by
    ext1 t; simp only [Pi.sub_apply,Pi.add_apply,histApply,sub_apply,map_sub]; abel
  unfold Variation
  rw [← he]
  exact HistoryEq.sub h ha hg

theorem sub (ha : α < μ p 1) (hg : Variation p α A c g v) :
    Variation p α A (b-c) (f-g) (u-v) := by
  have he := h.diff ha hg
  rw [sub_self,show histApply 0 u = 0 by ext1 t; simp [histApply],zero_add] at he
  exact he

theorem smul (r : ℝ) : Variation p α A (r • b) (r • f) (r • u) := by
  have he := HistoryEq.smul h r
  rw [smul_add,show r • histApply A u = histApply A (r • u) by ext1 t; simp [histApply]] at he
  exact he

theorem bound (hw : WeightGap p σ α) (hl : L < σ) (hA : HistBound 0 L A)
    (hb : ‖b‖ ≤ B) (hf : HistBound α N f) :
    HistBound α (linearCost σ L B N) u :=
  HistoryEq.bound h hw hl hb (fun _ hu => (hA.act hu).add hf)

theorem unique (hw : WeightGap p σ α) (hl : L < σ) (hA : HistBound 0 L A)
    (hv : Variation p α A b f v) : u = v := by
  have hh := h.sub hw.alpha_lt hv
  rw [sub_self,sub_self] at hh
  have he := hh.bound hw hl hA (norm_zero : ‖(0:Phase)‖ = 0).le (HistBound.zero α)
  simpa [linearCost,HistBound.zero_iff,sub_eq_zero] using he

end Variation

end FoldManifolds
