module
public import Solution.Assembly.Forcing
public import Solution.Comparison.Omission
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common-label response column for two nested projections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j k l : ℕ} {e τ t i K b C M H D a d P₀ U : ℝ}
  {Y Z Y' Z' F G : Path}

def baseShift (p : Data) (n : ℕ) (e τ i : ℝ) (j : ℕ) (Z Z' Y' : Path) : Path := fun t =>
  obs p i (tilt p e τ j t •
    ((cutForce p n e t (Z t+Y' t)-cutForce p n e t (Z t)) -
      (cutForce p n e t (Z' t+Y' t)-cutForce p n e t (Z' t))))

def tailShift (p : Data) (n : ℕ) (e τ i : ℝ) (j : ℕ) (Z Y' : Path) : Path := fun t =>
  obs p i (tilt p e τ j t •
    (cutForce p n e t (Z t + restrictPair n (Y' t))-cutForce p n e t (Z t+Y' t)))

def rankPath (p : Data) (i : ℝ) (Z Z' : Path) : Path := fun t => obs p i (Z t - Z' t)

namespace ColumnGate
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g : ColumnGate p l b C M e j H D) (hi : i ∈ Icc (-p.h) p.h)
include h he g hi

theorem compare_shift (hp : PrefixBound p e τ j P₀ (rankPath p i Z Z')) (n : ℕ) (Y' : Path) :
    ShiftLoad p l b C M e τ j Y' P₀ (baseShift p n e τ i j Z Z' Y') := by
  refine ⟨fun t ht => ⟨_,norm_nonneg _,hp _ ht,?_⟩⟩
  rw [baseShift,obs_smul hi.2]
  exact (h.exchange_rows he g.parameter.2 g.row ht hi n (Z t) (Z' t) (Y' t)).scale he.1.le
    (by rw [abs_of_pos (tilt_pos _ _ _ _ _)]; exact le_rfl)
    (by rw [abs_of_pos (tilt_pos _ _ _ _ _)]; exact le_rfl)

theorem compare_tail (hz : d ∈ Icc 0 P₀)
    (hy : ∀ t ∈ stepInterval p e, ‖obs p i (tilt p e τ j t • (Y' t - restrictPair n (Y' t)))‖ ≤ d)
    (Z : Path) :
    Charge p e j (D^10*P₀) (D^10*(rowDecay p j*P₀+d)) (D^10*(rowDecay p j*P₀+d))
      (tailShift p n e τ i j Z Y') := by
  have hD := g.pos
  have hp := hz.1.trans hz.2
  have hδ := rowDecay_pos p g.row
  have hd := hz.1
  have hh : timeSpan p e*(D*d) ≤ D^10*(rowDecay p j*P₀+d) :=
    (mul_le_mul_of_nonneg_right g.span_le (mul_nonneg hD.le hd)).trans
      ((show D*(D*d) = D^2*d by ring).le.trans ((g.pow hd (by decide : 2 ≤ 10)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))))
  refine (Charge.uniform (mul_nonneg hD.le hd) ?_).mono ?_ hh hh
  rotate_left
  · exact (mul_le_mul_of_nonneg_left hz.2 hD.le).trans
      (by simpa only [pow_one] using g.pow hp (by decide : 1 ≤ 10))
  intro t ht
  have hb := h.lipschitz he ht hi n (Z t+restrictPair n (Y' t)) (Z t+Y' t)
  have hv := hy t ht
  rw [obs_smul hi.2,norm_smul] at hv
  rw [add_sub_add_left_eq_sub,obs_sub p hi.2 (restrictPair n (Y' t)),norm_sub_rev,
    ← obs_sub p hi.2] at hb
  rw [tailShift,obs_smul hi.2,norm_smul]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul g.lip_le hv (by positivity) hD.le

theorem compare (hτ : τ ∈ stepInterval p e)
    (hy : Mixed p n e τ j a Z Y) (hy' : Mixed p m e τ j a Z' Y')
    (hz : ContinuousOn Z (stepInterval p e)) (hz' : ContinuousOn Z' (stepInterval p e))
    (hn : Subrank n m) (hj : j < n) (ha : |a| ≤ 1)
    (hU : 0 ≤ U) (hgap : e*μ p n ≤ U*slowGap p e j n)
    (hp : PrefixBound p e τ j P₀ (rankPath p i Z Z'))
    (hd : omittedCost p l b C e H*((n:ℝ)^(i-p.h-2)*U)*|a| ∈ Icc 0 P₀)
    (ht : t ∈ stepInterval p e) :
    ResponseColumn p e j (columnCost D) (columnUniform p l b C M H) P₀ 0 |a|
      (omittedCost p l b C e H*((n:ℝ)^(i-p.h-2)*U)*|a|) (sharedStep p n e τ i j Y Y' t) := by
  obtain ⟨F,hF,hf,hv⟩ := hy.compare_formula hy' h.toCutDomain he hτ hz hz' hn (.inr hj) hi.2
  have hb := h.tilt_bounds he g.toStepGate hτ hz' hy' ha
  have ho := g.compare_tail h he hi hd (fun _ hr =>
    hy'.omitted h.toCutDomain he (by linarith [g.parameter.2]) hτ hz' hb
      (zero_le_one.trans g.H_one) hj hi hU hgap hr) Z
  refine g.allowance h hτ hb (g.compare_shift h he hi hp n Y') hF hf hd
    (by rw [abs_zero]; exact hd.1.trans hd.2) (by simp) ho ?_ ht
  intro r hr
  have hs := (h.step_source he g.parameter.2 g.row hr hi n
    (Z r + Y r) (Z r + restrictPair n (Y' r))).scale (tilt p e τ j r)
  rw [add_sub_add_left_eq_sub,← obs_smul hi.2,← obs_smul hi.2] at hs
  rw [hv _ hr,Pi.add_apply,baseShift,tailShift,← obsCL_apply hi.2,← obsCL_apply hi.2,
    ← obsCL_apply hi.2,← map_add,← map_sub,← smul_add,← smul_sub,obsCL_apply]
  convert hs using 2
  congr 2
  abel_nf

end ColumnGate

end FoldManifolds
