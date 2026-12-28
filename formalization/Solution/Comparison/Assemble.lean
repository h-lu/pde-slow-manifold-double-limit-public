module
public import Solution.Comparison.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform rank comparison of arbitrary finite prefixes
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j k l : ℕ} {e τ t i K b C M H D a d P₀ U : ℝ}
  {Y Z Y' Z' F G : Path}

variable {v : X} {ys ys' : ℕ → Path} {E₀ R : ℝ}

/-- All spectral smallness and radius conditions used by the prefix estimates. -/
structure ChainGate (p : Data) (l : ℕ) (b C M e H D R : ℝ) : Prop where
  parameter : e ∈ Ioc 0 p.b
  small : R ≤ 1
  column : ∀ j ≥ J p e, ColumnGate p l b C M e j H D
  assembly : AssemblyGate p e (columnCost D) (columnUniform p l b C M H) R

def rankBase (p : Data) (l : ℕ) (b C e E₀ : ℝ) :=
  E₀ + inverseScale p/e * (2*forceBound p l b C)

def rankBound (p : Data) (l : ℕ) (b C e H D E₀ : ℝ) :=
  2*(rankBase p l b C e E₀ + 6*columnCost D*omittedCost p l b C e H)

namespace ChainGate
variable (g : ChainGate p l b C M e H D R)
include g

theorem initial : ColumnGate p l b C M e (J p e) H D := g.column _ le_rfl

theorem exp_one : 1 ≤ columnCost D :=
  one_le_pow₀ (one_le_pow₀ g.initial.one)

theorem omitted_nn : 0 ≤ omittedCost p l b C e H := by
  have := inverseScale_pos g.assembly.length
  have := zero_le_one.trans g.initial.H_one
  have := g.initial.lip
  have := g.parameter.1
  unfold omittedCost; positivity

theorem base_nn (hE : 0 ≤ E₀) : 0 ≤ rankBase p l b C e E₀ := by
  have := inverseScale_pos g.assembly.length
  have := g.parameter.1
  have := g.initial.entry
  unfold rankBase forceBound compositionBound; positivity

theorem rank_le (hE : 0 ≤ E₀) :
    omittedCost p l b C e H ≤ rankBound p l b C e H D E₀ := by
  unfold rankBound
  linarith [g.base_nn hE,g.omitted_nn,le_mul_of_one_le_left g.omitted_nn g.exp_one]

theorem compare_prefix (h : ForceJets p l K b C M) (hτ : τ ∈ stepInterval p e)
    (hy : Increments p n e τ v Z ys) (hy' : Increments p m e τ v Z' ys')
    (hz : Extended p n e (past p e) (last p e) Z) (hz' : Extended p m e (past p e) (last p e) Z')
    (hn : Subrank n m) (hk : k ∈ Icc (J p e) n) (hi : i ∈ Icc (-p.h) p.h)
    (hv : ‖v‖ ≤ R) (hU : 1 ≤ U) (hgap : ∀ j ∈ Ico (J p e) k, e*μ p n ≤ U*slowGap p e j n)
    (hE : 0 ≤ E₀) (hs : ∀ t ∈ stepInterval p e, ‖obs p i (Z t-Z' t)‖ ≤ E₀*(n:ℝ)^(i-p.h-2)) :
    ‖obs p i (partialPath Z ys k τ - partialPath Z' ys' k τ)‖ ≤
      rankBound p l b C e H D E₀ * ((n:ℝ)^(i-p.h-2)*U) := by
  let W := (n:ℝ)^(i-p.h-2)*U
  let A := omittedCost p l b C e H
  let T := rankBound p l b C e H D E₀
  have hw : 0 ≤ W := mul_nonneg (by positivity) (zero_le_one.trans hU)
  have ha : 0 ≤ A := g.omitted_nn
  have ht : A ≤ T := g.rank_le hE
  have ht' := ha.trans ht
  have hd : SquareBound (J p e) k R (fun j => |v j|) :=
    (SquareBound.vector v _ _).mono hv (fun _ _ => ⟨abs_nonneg _,le_rfl⟩)
  have hb := (hd.scale (mul_nonneg ha hw)).mono
    (mul_le_of_le_one_right (mul_nonneg ha hw) g.small) (g := fun j => A*W*|v j|)
    (fun _ _ => ⟨by positivity,le_rfl⟩)
  have hasm : Assembly p e τ k (columnCost D) (columnUniform p l b C M H)
      R 0 (A*W) (rankBase p l b C e E₀*W) (T*W) (fun _ => 0)
      (fun j => |v j|) (fun j => A*W*|v j|) (sharedColumns p n e τ i ys ys')
      (differencePaths p i Z Z' ys ys') := by
    refine ⟨g.assembly,.const_zero _ _,hd,hb,mul_nonneg ht' hw,?_,?_,?_⟩
    · unfold T rankBound A
      exact le_of_eq (by ring)
    · intro j hj r hr
      have hu := hy.residual hy' h.toCutDomain g.parameter (by linarith [g.initial.parameter.2])
        hi hz' ⟨hj.1,hj.2.trans hk.2⟩ hr
      refine hu.trans ((add_le_add (hs r hr) le_rfl).trans ?_)
      have hp := le_mul_of_one_le_right (mul_nonneg (g.base_nn hE)
        (by positivity : 0 ≤ (n:ℝ)^(i-p.h-2))) hU
      unfold rankBase at hp ⊢
      unfold W
      linarith only [hp]
    · intro j hj hp t ht₀
      have hjn := hj.2.trans_le hk.2
      have hm : keeps n j := .inr hjn
      have h₁ := hy j
      have h₂ := hy' j
      rw [ite_eq_left (And.intro hj.1 hm)] at h₁
      rw [ite_eq_left (And.intro hj.1 (hn j hm))] at h₂
      exact (g.column _ hj.1).compare h g.parameter hi hτ h₁.1 h₂.1
        (hy.extended hz j).continuous (hy'.extended hz' j).continuous hn hjn
        ((hd.le hj).trans g.small) (zero_le_one.trans hU) (hgap _ hj) hp
        ⟨hb.pos _ hj,(hb.le hj).trans (mul_le_mul_of_nonneg_right ht hw)⟩ ht₀
  exact hasm.observe hτ ⟨hk.1,le_rfl⟩

end ChainGate

end FoldManifolds

