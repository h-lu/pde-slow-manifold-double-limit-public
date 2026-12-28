module
public import Solution.FixedChart.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovery of all labels using the tested tail estimate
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
variable {C₀ C₁ η ζ E₁ c U : ℝ} {κ : ℕ → Critical} {ρ : ℝ}
variable {H₀ c₀ c₁ : ℝ}

structure BandRecovery (p : Data) (l n : ℕ) (K b C M e H N E₀ δ : ℝ) (S : Family) : Prop extends
    BandPlan p l n K b C M e H N E₀ S where
  root : RootDomain p δ
  seed : Starter p n e (S.A e) (S.crit n) (S.m e n)
  entrance : EntranceData p n (S.crit n)
  gap : SeedGap p e (forceLip p l b C)
  tail : TailBounds p n e E₀ (S.m e n)
  tiny : E₀ * logLoss p (J p e) ≤ 1/2

namespace BandRecovery
variable (q : BandRecovery p l n K b C M e H N E₀ δ S)
include q

theorem in_domain (hx : x ∈ strip (horizon p e) (2*p.r)) : x ∈ jetDomain p e :=
  jetDomain_mem q.force.order q.force.entry q.chain.parameter.1 hx

theorem tail_derivative (hx : x ∈ strip (horizon p e) (2*p.r)) (hj : J p e ≤ j) (v : W) :
    ‖fderiv ℝ (remainder p n e (S.m e n) j) x (par 0 v)‖ ≤ E₀ * logLoss p j * ‖v‖ := by
  have hv := ((q.tail.ambient q.cost hx hj).2 p.h q.hh).2 v
  rwa [obs_self,lower_self,norm_ext,mul_assoc E₀] at hv

theorem tail_label_lip (hm : J p e ≤ m) (hx : x ∈ strip (horizon p e) (2*p.r))
    (hy : y ∈ strip (horizon p e) (2*p.r)) (ht : x.fst = y.fst) :
    ‖remainder p n e (S.m e n) m x - remainder p n e (S.m e n) m y‖ ≤
      E₀ * logLoss p m * ‖x.snd-y.snd‖ :=
  same_strip_lip hx hy ht (mul_nonneg q.cost (logLoss_pos _ ((J_pos p e).trans_le hm)).le)
    (fun _ hz => (q.remainder_smooth (q.in_domain hz) _).differentiableAt one_ne_zero)
    (fun _ hz v => q.tail_derivative hz hm v)

theorem active_bound (hx : x ∈ jetDomain p e) (hy : y ∈ jetDomain p e)
    (ht : x.fst = y.fst) :
    ‖activeLow p n e x.snd - activeLow p n e y.snd‖ ≤
      activeCost p l b C e * ‖lift n (S.m e n).ψ x-lift n (S.m e n).ψ y‖ :=
  (q.chain.active_recovery q.force.toCutDomain q.root q.seed q.entrance q.wide
    q.gap hx.1 hy.1 ht).trans
    (mul_le_mul_of_nonneg_left (q.base_difference hx.1 hy.1) (activeCost_nn _ _ _ _ _))

theorem label_bound (hx : x ∈ strip (horizon p e) (2*p.r))
    (hy : y ∈ strip (horizon p e) (2*p.r))
    (ht : x.fst = y.fst) :
    ‖x.snd-y.snd‖ ≤ labelCost p l b C e E₀ * ‖lift n (S.m e n).ψ x-lift n (S.m e n).ψ y‖ := by
  have ha := q.active_bound (q.in_domain hx) (q.in_domain hy) ht
  have hs := q.base.lip_low q.cost q.force.order (q.in_domain hx) (q.in_domain hy) ht
  have hr := (q.tail_label_lip le_rfl hx hy ht).trans
    (mul_le_mul_of_nonneg_right q.tiny (norm_nonneg _))
  have hu := congrArg₂ (·-·) (q.wide.lift_start (q.in_domain hx).1) (q.wide.lift_start (q.in_domain hy).1)
  rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,
    ← map_sub,sub_sub_sub_comm x.snd] at hu
  have hv := slowAxis_label_estimate _ _ hu (by rw [ht,sub_self])
  have hE := q.cost
  have hb := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ E₀*(2+(J p e:ℝ)^2)+1 by positivity)
  unfold labelCost
  linarith only [hv,hs,hr,hb]

end BandRecovery

namespace BandRecovery
variable (q : BandRecovery p l n K b C M e H N E₀ δ S)
include q

theorem lower_lip (hx : x ∈ strip (horizon p e) (2*p.r)) (hy : y ∈ strip (horizon p e) (2*p.r)) :
    ‖x-y‖ ≤ bandInverseCost p l b C M e H N E₀ *
      ‖lift n (S.m e n).ψ x - lift n (S.m e n).ψ y‖ := by
  let z := par x.fst y.snd
  let g := lift n (S.m e n).ψ
  let U := bandLiftCost p l b C M e H N E₀
  let L := labelCost p l b C e E₀
  have hz : z ∈ strip (horizon p e) (2*p.r) := ⟨hx.1,hy.2⟩
  have hh : ‖y-z‖ = |x.fst-y.fst| := by
    change ‖par y.fst y.snd - par x.fst y.snd‖ = _
    rw [par_sub,sub_self,par_time_norm,abs_sub_comm]
  have ht := q.time_recovery (q.in_domain hx).1 (q.in_domain hy).1
  have hu : ‖g x - g z‖ ≤ (1+U*e⁻¹)*‖g x-g y‖ := by
    rw [add_mul,one_mul,mul_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g y) _).trans
      (add_le_add le_rfl ((q.lift_lip (q.in_domain hy) (q.in_domain hz)).trans ?_))
    rw [hh]
    exact mul_le_mul_of_nonneg_left ht (q.lift_cost_pos (q.in_domain hx)).le
  have ha : ‖x.snd-y.snd‖ ≤ L*((1+U*e⁻¹)*‖g x-g y‖) :=
    (q.label_bound hx hz rfl).trans (mul_le_mul_of_nonneg_left hu (labelCost_pos _ _ _ _ _ q.cost).le)
  have hd : ‖x-y‖ ≤ |x.fst-y.fst| + ‖x.snd-y.snd‖ :=
    norm_par_le (x.fst-y.fst) (x.snd-y.snd)
  refine hd.trans ((add_le_add ht ha).trans_eq ?_)
  unfold bandInverseCost L U g
  ring

theorem bilip : BiLip (bandChartCost p l b C M e H N E₀) (lift n (S.m e n).ψ) (strip (horizon p e) (2*p.r)) := by
  intro x hx y hy
  exact ⟨(q.lower_lip hx hy).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_max_right _ _)) (norm_nonneg _)),(q.lift_lip (q.in_domain hx) (q.in_domain hy)).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))⟩

end BandRecovery


end FoldManifolds

