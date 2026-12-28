module
public import Solution.Alignment.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuation of all three estimates up to the exit level
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}

def deviations (P₀' N W₀ : ℝ) (x y : X) (d : ℝ) :=
  max (|d|-W₀) (max (‖x‖-N*W₀) (‖y‖-P₀'*W₀))

theorem deviations_le : deviations P₀' N W₀ x y d ≤ 0 ↔ Within P₀' N W₀ x y d := by
  rw [deviations,max_le_iff,max_le_iff,sub_nonpos,sub_nonpos,sub_nonpos]
  exact ⟨fun ⟨hd,hx,hy⟩ => ⟨hd,hx,hy⟩,fun h => ⟨h.late,h.fast,h.slow⟩⟩

theorem deviations_lt : deviations P₀' N W₀ x y d < 0 ↔
    |d| < W₀ ∧ ‖x‖ < N*W₀ ∧ ‖y‖ < P₀'*W₀ := by
  rw [deviations,max_lt_iff,max_lt_iff,sub_neg,sub_neg,sub_neg]

def checkBounds (p : Data) (n : ℕ) (s e P₀' N H τ τ' W₀ : ℝ) (Y Z : Path) (φ : ℝ → ℝ) (v : ℝ) :=
  deviations P₀' N (earlyWeight H e τ τ' W₀ φ v)
    (fastDiff p n s Y (Z ∘ φ) v) (slowDiff p n s Y Z (earlier φ v)) (timeSlip e φ v)

structure ComparisonStart (p : Data) (n l : ℕ) (b C s e Δ r H τ τ' W₀ : ℝ)
    (Y Z : Path) (φ : ℝ → ℝ) : Prop where
  pos : 0 < W₀
  small : W₀*Real.exp (H*(2*p.b)) ≤ r
  loss : rowLoss p l b C*Δ ≤ W₀
  late : |timeSlip e φ τ| < W₀
  fast : ‖fastDiff p n s Y (Z ∘ φ) τ‖ < W₀
  slow : ‖slowDiff p n s Y Z (min τ τ')‖ < W₀

namespace Aligned
variable (h : Aligned z a r D₀ ι e n m Y Z t u t' u' s Δ τ τ' φ)
include h

theorem check_cont (P₀' N H W₀ : ℝ) :
    ContinuousOn (checkBounds p n s e P₀' N H τ τ' W₀ Y Z φ) (Icc τ t) := by
  have hv := h.weight_cont H W₀
  have hi := (h.first.positive_start.le.trans h.early_start).trans h.change.earlier.order'
  have hj := h.pair.slow (T := min t t') ⟨hi,(min_le_left _ _).trans h.first.exit.2.le⟩
    ((min_le_right _ _).trans h.second.exit.2.le)
  have hs := hj.cont.comp h.change.earlier.cont
    (fun _ hx => Icc_subset_Icc_left (h.first.positive_start.le.trans h.early_start)
      (h.change.earlier.maps hx))
  exact (h.slip.value.abs.sub hv).sup ((h.fast.cont.norm.sub (hv.const_mul _)).sup
    (hs.norm.sub (hv.const_mul _)))

variable (M₀ : Margin z a r ι P₀' N H)
include M₀

variable (hj : ComparisonStart p n q.l q.b q.C s e Δ r H τ τ' W₀ Y Z φ)
include hj

theorem start_strict : checkBounds p n s e P₀' N H τ τ' W₀ Y Z φ τ < 0 := by
  rw [checkBounds,h.weight_left,h.change.earlier.left,deviations_lt]
  exact ⟨hj.late,hj.fast.trans_le (le_mul_of_one_le_left hj.pos.le M₀.fast),
    hj.slow.trans_le (le_mul_of_one_le_left hj.pos.le M₀.slow)⟩

theorem strict (hv : v ∈ Icc τ t) (hw : PastBounds p n s e P₀' N H τ τ' W₀ Y Z φ v) :
    checkBounds p n s e P₀' N H τ τ' W₀ Y Z φ v < 0 := by
  let R := earlyWeight H e τ τ' W₀ φ v
  have hh := h.weight_size M₀.weight hj.pos.le hv
  have h₁ := hh.2.trans hj.small
  have h₂ := hj.loss.trans hh.1
  have h₃ := hj.pos.trans_le hh.1
  have hr := (h.fast.restrict le_rfl hv.1 hv.2).constant (μ_nonneg p 1)
    (fun _ => le_max_left _ _) (hj.fast.trans_le (hh.1.trans (le_mul_of_one_le_left h₃.le M₀.fast)))
    (fun _ hx => h.load_bound M₀ (Icc_subset_Icc_right hv.2 hx) h₁ h₂ (h.past M₀ hj.pos hv hw hx))
  have hd := (h.slip.restrict le_rfl hv.2).inside (hj.late.trans_le hh.1)
    (fun _ hx => h.clock_sign M₀ (Icc_subset_Icc_right hv.2 hx) h₁ h₂ (h.past M₀ hj.pos hv hw hx) h₃)
    hv.1
  exact deviations_lt.mpr ⟨hd,hr,h.slow_strict M₀ hj.pos hj.loss hv hw hj.slow.le⟩

theorem all (hv : v ∈ Icc τ t) :
    InBounds p n s e P₀' N (earlyWeight H e τ τ' W₀ φ v) Y Z φ v := by
  apply deviations_le.mp
  change checkBounds p n s e P₀' N H τ τ' W₀ Y Z φ v ≤ 0
  by_contra! hn
  obtain ⟨w,hw,hf⟩ := exists_first
    ((h.check_cont P₀' N H W₀).mono (Icc_subset_Icc_right hv.2))
      (h.start_strict M₀ hj) hn.le hv.1
  exact (h.strict M₀ hj (Icc_subset_Icc_right hv.2 (Ioc_subset_Icc_self hw))
    (fun _ hx => deviations_le.mp (hf.closed_le hx))).ne hf.2.1

end Aligned

end FoldManifolds

