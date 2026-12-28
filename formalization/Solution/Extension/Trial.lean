module
public import Solution.Extension.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An arbitrary finite trial stays in the original range at every prefix
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}

theorem Trial.prefix_fluc (h : Trial p n e η P₀ m) (hx : x₀ ∈ cylinder n (horizon p e) (2*p.r))
    (j : ℕ) (ht : t ∈ stepInterval p e) : fluc n (prefixPath p e m x₀ j t) := by
  change fluc n (partialPath (m.start (low p e x₀.snd)) (m.inc x₀) j t)
  induction j with
  | zero =>
    rw [partialPath_zero]
    exact (h.1 _ (low_mem hx.2 p e) (low_idem _ _ _)).1.fluc ht
  | succ j ih =>
    rw [partialPath_succ]
    have hy := (h.2 _ hx).1 j
    split at hy
    · exact ih.add (hy.fluc ht)
    · rw [hy,add_zero]
      exact ih

theorem RangeBox.resize (h : RangeBox p E₀) (r : ℝ) : RangeBox {p with r := r} E₀ :=
  ⟨h.order,h.length,h.cutoff,h.radius,h.time,h.smooth⟩

theorem SectionBox.resize (h : SectionBox p A V L b) (r : ℝ) : SectionBox {p with r := r} A V L b :=
  ⟨h.sections,h.upper,h.vertical,h.rate,h.gap,h.box⟩

theorem RangeExtension.resize (h : RangeExtension p A V E₀ R) (r : ℝ) :
    RangeExtension {p with r := r} A V E₀ R :=
  ⟨h.fast,h.slow,h.cut,⟨h.fast,h.slow,h.frozen.values⟩,h.admissible,h.fast_fix,h.slow_fix,h.roots⟩
namespace RangeExtension
variable (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀)
include h hr

theorem frozen_values (hs : SectionBox p A V L b) (hw : PhysicalBox p A V w) :
    SameValues p R 0 w :=
  ⟨hr.length,fun s _ => (h.frozen.values _ (hw s).1 _ (hw s).2).1,
    fun s _ => (h.frozen.values _ (hw s).1 _ (hw s).2).2,
    fun s _ => ⟨⟨h.fast.contDiffAt,h.slow.contDiffAt⟩,hs.original (hw s).1 (hw s).2⟩⟩

theorem trial (hs : SectionBox p A V L b) (hK : AlgebraBound p K) (he : e ∈ Ioc 0 E₀)
    (hη : η ≤ H) (hu : |ub p| + K*η ≤ A) (hv : p.b + K*(2*p.r) ≤ V)
    (hm : Trial (viaReaction p R) n e η P₀ m) : Trial p n e H P₀ m := by
  have ha := h.base hr hs
  have hk := zero_le_one.trans hK.1
  refine ⟨fun w hw hl => ?_,fun x hx => ?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm.1 w hw hl
    change ‖(m.start w (past p e)).fst - flat (P₀ (past p e) - ub {p with R := R}) -
      flat (ub {p with R := R})‖ < η at h₃
    rw [ha] at h₃
    let y := (m.start w (past p e)).fst - flat (P₀ (past p e) - ub p)
    change Elliptic (viaReaction p R) n ((m.start w (past p e)).fst -
      flat (P₀ (past p e) - ub {p with R := R})) (atBase p w) at h₄
    rw [ha] at h₄
    have hp : PhysicalBox p A V (pt y (atBase p w)) := by
      have hy := (add_le_add_right (mul_le_mul_of_nonneg_left h₃.le hk) _).trans hu
      have hz := (add_le_add_right (mul_le_mul_of_nonneg_left hw.2.le hk) _).trans hv
      have hb := physical_flat (V := V) hr.order hr.length hK (y := y - flat (ub p)) (a := ub p)
        (z := ext w) (v := p.b) hy (by rw [abs_of_pos hr.entry,norm_ext]; exact hz)
      rw [add_sub_cancel] at hb
      exact hb
    exact ⟨(h.extended hr he (Subset.refl _)).mp h₁,h₂,h₃.trans_le hη,
      ((h.frozen_values hr hs hp).elliptic n).mp h₄,h₅⟩
  · obtain ⟨hi,hv⟩ := hm.2 x hx
    refine ⟨fun j => ?_,hv⟩
    have hj := hi j
    rw [show J (viaReaction p R) e = J p e from rfl] at hj
    split at hj
    · next hj' =>
      rw [ite_eq_left hj']
      exact (h.mixed hr he (fun _ ht => hm.prefix_fluc hx j ht)).mp hj
    · next hj' => rwa [ite_eq_right hj']

end RangeExtension

end FoldManifolds
