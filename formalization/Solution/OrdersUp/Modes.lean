module
public import Solution.OrdersUp.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher energies for composition by a smooth reaction on the working box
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

theorem UpPair.compose {x : E} {F : Scalar} (hu : UpPair p d M x)
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hx : FieldBox K b e x) (hf : ScalarBudget l b C F) (hl : p.h+d ≤ l) :
    Rise p d (compCost p C (M+M) l (p.h+d)) (composeX p F e x) := by
  let f := fun n => evalPoly p (Finset.range n) F e (coeff p x.fst) (coeff p x.snd)
  have ht (j : ℕ) : Tendsto (fun n => scalarMode p (f n) j) atTop
      (𝓝 (scalarMode p (atField p F e x) j)) := by
    refine scalarMode_limit hL (fun n => evalPoly_continuous hf (hx.polys ha _))
      (fun n s hs => hf.value ((hx.polys ha _).mem hs)) ?_ j
    intro s _
    exact (hf.2 _ (hx.mem ha s)).1.continuousAt.tendsto.comp
      ((hasSum_field p hh hL x.fst s).tendsto_sum_nat.prodMk_nhds
        ((hasSum_field p hh hL x.snd s).tendsto_sum_nat.prodMk_nhds tendsto_const_nhds))
  have hm := (hx.mode_bound hh hL ha hf (by linarith [(Nat.cast_nonneg (α := ℝ) d)])
    le_rfl).1
  intro r
  refine le_trans (le_of_eq ?_) (show energySum p (p.h+d) r
    (scalarMode p (atField p F e x)) ≤ _ from ?_)
  · apply Finset.sum_congr rfl
    intro j _
    rw [composeX,pack_apply hm]
    change (q p j)^d*((q p j)^(p.h/2)*scalarMode p (atField p F e x) j)^2 = _
    rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast (q_pos p _).le,
      ← Real.rpow_natCast,← Real.rpow_add (q_pos p _)]
    ring_nf
  refine le_of_tendsto (energySum_limit p ht _ _) (Eventually.of_forall fun n => ?_)
  apply evalPoly_cost hL hf (hx.polys ha _) ⟨by linarith [Nat.cast_nonneg (α := ℝ) d],hl⟩
  rw [sumEnergy_eq]
  exact add_le_add (hu.fast.energy _) (hu.slow.energy _)

theorem UpPair.forcing (hu : UpPair p d M (cutPoint p e t v))
    (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hx : FieldBox K b e (cutPoint p e t v)) (hf : Budget l b C p.R)
    (hl : p.h+d ≤ l) (he : e ∈ Ioc 0 1) (n : ℕ) :
    UpPair p d (compCost p C (M+M) l (p.h+d)) (cutForce p n e t v) := by
  refine ⟨(hu.compose hh hL ha hx hf.scalar.1 hl).project n,?_⟩
  refine ((hu.compose hh hL ha hx hf.scalar.2 hl).project n).contract ?_
  intro j
  rw [cutForce_snd,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos he.1,Q_apply]
  split
  · simp
  exact mul_le_of_le_one_left (abs_nonneg _) he.2

end FoldManifolds

