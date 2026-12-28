module
public import Solution.Starter.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging the active columns, rank loss and velocity estimates to the same exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {D₀ R E₀ C₀ : ℝ}

namespace StartGate
variable (g : StartGate p l b C δ e R E₀)
include g

theorem pos : 0 < R := by linarith [g.large]

theorem spend : 8*R^4 ≤ E₀ := by
  have hR := g.large
  have h : 8 ≤ R^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ R^4)).trans
    (le_trans (le_of_eq (by ring)) g.cap)

theorem power {j : ℕ} (hj : j ≤ 4) : R^j ≤ R^4 :=
  pow_le_pow_right₀ (show 1 ≤ R by linarith [g.large]) hj

theorem column : flowCost p l b C e * (rootLip p+1) ≤ E₀ := by
  have hr := g.pos
  have hf := flowCost_pos p l b C e
  refine (mul_le_mul_of_nonneg_left g.lip hf.le).trans
    ((mul_le_mul_of_nonneg_right g.flow hr.le).trans (le_trans ?_ g.spend))
  linarith only [g.power (by decide : 2 ≤ 4),pow_nonneg hr.le 4]

theorem early :
    flowCost p l b C e * (forceBound p l b C + (1+(J p e:ℝ)^2*μ p 1) +
      stepLength p e*timeLip p l b C) ≤ E₀*(1+(J p e:ℝ)^2) := by
  have hr := g.pos
  have hf := flowCost_pos p l b C e
  have ht := mul_le_mul g.duration g.time (timeLip_nn _ _ _ _) hr.le
  have hk := mul_le_mul_of_nonneg_left g.spectrum (sq_nonneg (J p e:ℝ))
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add g.force (add_le_add_right hk 1)) ht) hf.le).trans
      ((mul_le_mul_of_nonneg_right g.flow (by positivity)).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right g.spend (by positivity))))
  have hx := g.power (by decide : 2 ≤ 4)
  linarith only [hx,g.power (by decide : 1 ≤ 4),g.power (by decide : 3 ≤ 4),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (J p e:ℝ)),
    mul_nonneg (pow_nonneg hr.le 4) (sq_nonneg (J p e:ℝ)),pow_nonneg hr.le 4]

theorem late :
    2*flowCost p l b C e * (δ/2 + p.d + stepLength p e *
      (2*forceBound p l b C + stepLength p e*timeLip p l b C)) ≤ E₀ := by
  have hr := g.pos
  have hf := flowCost_pos p l b C e
  have ht := mul_le_mul g.duration g.time (timeLip_nn _ _ _ _) hr.le
  have hb : 0 ≤ forceBound p l b C :=
    mul_nonneg (add_nonneg zero_le_one (g.parameter.1.le.trans g.parameter.2)) (Real.sqrt_nonneg _)
  have hl : 0 ≤ stepLength p e * timeLip p l b C := by
    have hu : 0 ≤ last p e :=
      div_nonneg (mul_nonneg (by norm_num) (g.parameter.1.le.trans g.parameter.2)) g.parameter.1.le
    have hz : past p e ≤ 0 := neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _)
    exact mul_nonneg (sub_nonneg.mpr (hz.trans hu)) (timeLip_nn _ _ _ _)
  have ha := mul_le_mul g.duration
    (add_le_add (mul_le_mul_of_nonneg_left g.force zero_le_two) ht)
    (add_nonneg (mul_nonneg zero_le_two hb) hl) hr.le
  refine (mul_le_mul_of_nonneg_left (add_le_add g.seed ha) (by positivity :
    0 ≤ 2*flowCost p l b C e)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left g.flow zero_le_two) (by positivity)).trans (le_trans ?_ g.spend))
  linarith only [g.power (by decide : 2 ≤ 4),g.power (by decide : 3 ≤ 4)]

theorem common (hL : 0 < p.L) (ht : t ∈ stepInterval p e) (h : CutDomain p l K b C) :
    Real.exp (forceLip p l b C*(t-past p e)) *
      (inverseScale p * (2+forceBound p l b C/e)) ≤ E₀ := by
  have hr := g.pos
  have hi := inverseScale_pos hL
  have ha := (mul_le_mul_of_nonneg_left (add_le_add_right g.rank 2) hi.le).trans
    (mul_le_mul_of_nonneg_right g.inverse (by positivity))
  refine (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans
    ((mul_le_mul_of_nonneg_right ((h.le_cost ht).trans g.flow) (by positivity)).trans
      (le_trans ?_ g.spend))
  linarith only [g.power (by decide : 2 ≤ 4),g.power (by decide : 3 ≤ 4),pow_nonneg hr.le 4]

end StartGate


end FoldManifolds

