module
public import Solution.Recovery.Lipschitz
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform inverse estimates at a fixed observation time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {a d P₀ : ℝ}

theorem activeLow_fixed (hx : ‖w‖ < 2*p.r) (n : ℕ) (e : ℝ) :
    activeLow p n e (activeLow p n e w) = activeLow p n e w :=
  activeLow_eq (activeLow_mem n e hx).1 (activeLow_mem n e hx).2

theorem StarterBounds.lip_low (hs : StarterBounds p S n e E₀) (hE : 0 ≤ E₀)
    (hh : 1/2 < p.h) (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e)
    (ht : x.fst = y.fst) :
    ‖starterMap p n e (S.m e n) x - starterMap p n e (S.m e n) y‖ ≤
      E₀*(2+(J p e:ℝ)^2)*‖activeLow p n e x.snd - activeLow p n e y.snd‖ := by
  have hf (z : D) (hz : z ∈ jetDomain p e) :
      starterMap p n e (S.m e n) (par z.fst (activeLow p n e z.snd)) =
        starterMap p n e (S.m e n) z :=
    congrArg (fun w => (S.m e n).start w z.fst) (activeLow_fixed hz.1.2 n e)
  have hu := hs.lip hE hh (jetDomain_pair hx (activeLow_mem n e hx.1.2).1.2)
    (jetDomain_pair hy (activeLow_mem n e hy.1.2).1.2)
  rwa [hf _ hx,hf _ hy,par_sub,ht,sub_self,par_norm] at hu

structure RecoveryPlan (p : Data) (l n : ℕ) (K b C M e H N E₀ δ : ℝ) (S : Family) : Prop extends
    JetPlan p l n K b C M e H N E₀ S where
  root : RootDomain p δ
  seed : Starter p n e (S.A e) (S.crit n) (S.m e n)
  entrance : EntranceData p n (S.crit n)
  gap : SeedGap p e (forceLip p l b C)
  tiny : tailJetCost p l b C M H N E₀ * logLoss p (J p e) ≤ 1/2

theorem slowAxis_label_estimate {z a b c : E} (w v : W)
    (he : z = a + b + c + slowAxis (w-v)) (hc : c = 0) :
    ‖w‖ ≤ ‖z‖ + ‖a‖ + ‖b‖ + ‖v‖ := by
  rw [← slowAxis_norm w,← slowAxis_norm v,
    show slowAxis w = z-a-b+slowAxis v by rw [he,hc,map_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

def labelCost (p : Data) (l : ℕ) (b C e E₀ : ℝ) :=
  2*(1 + (E₀*(2+(J p e:ℝ)^2)+1)*activeCost p l b C e)

theorem labelCost_pos (p : Data) (l : ℕ) (b C e : ℝ) (hE : 0 ≤ E₀) :
    0 < labelCost p l b C e E₀ := by
  have := activeCost_nn p l b C e
  unfold labelCost
  positivity

namespace RecoveryPlan
variable (q : RecoveryPlan p l n K b C M e H N E₀ δ S)
include q

theorem active_bound (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e)
    (ht : x.fst = y.fst) :
    ‖activeLow p n e x.snd - activeLow p n e y.snd‖ ≤
      activeCost p l b C e * ‖lift n (S.m e n).ψ x-lift n (S.m e n).ψ y‖ :=
  (q.chain.active_recovery q.force.toCutDomain q.root q.seed q.entrance q.wide
    q.gap hx.1 hy.1 ht).trans
    (mul_le_mul_of_nonneg_left (q.base_difference hx.1 hy.1) (activeCost_nn _ _ _ _ _))

theorem label_bound (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e)
    (ht : x.fst = y.fst) :
    ‖x.snd-y.snd‖ ≤ labelCost p l b C e E₀ * ‖lift n (S.m e n).ψ x-lift n (S.m e n).ψ y‖ := by
  have ha := q.active_bound hx hy ht
  have hs := q.base.lip_low q.cost q.force.order hx hy ht
  have hr := (q.tail_label_lip le_rfl hx hy ht).trans
    (mul_le_mul_of_nonneg_right q.tiny (norm_nonneg _))
  have hu := congrArg₂ (·-·) (q.wide.lift_start hx.1) (q.wide.lift_start hy.1)
  rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,
    ← map_sub,sub_sub_sub_comm x.snd] at hu
  have hv := slowAxis_label_estimate _ _ hu (by rw [ht,sub_self])
  have hE := q.cost
  have hb := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ E₀*(2+(J p e:ℝ)^2)+1 by positivity)
  unfold labelCost
  linarith only [hv,hs,hr,hb]

end RecoveryPlan

end FoldManifolds

