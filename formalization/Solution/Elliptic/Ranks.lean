module
public import Solution.Elliptic.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the entrance rank for fixed, shifted and projected labels
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C s e r δ M : ℝ} {n m j : ℕ} {x y : E} {F : Scalar}
  {u v u' v' : X} {w w' : W} {k : Critical}

variable {k' : Critical}

def rootRankLip (p : Data) (M : ℝ) :=
  2*inverseScale p * (M/rootGap p * (rootLip p+1) + rootFluxLip p)

theorem RootStability.derivative_rank (h : RootStability p δ M)
    (hg : EntranceData p n k) (hg' : EntranceData p m k') (hn : 0 < n) (hnm : Subrank n m)
    (hw : w ∈ ballN n (2*p.r)) (z : W) (hz : clip n z = clip m z) :
    ‖fderiv ℝ (baseLift p n k) w z - fderiv ℝ (baseLift p m k') w z‖ ≤
      rootRankLip p M * (n:ℝ)^(-2:ℝ) * ‖z‖ := by
  have h₀ := h.gap
  have h₁ := h.nn
  have h₂ := one_pos.trans_le h.lip
  have hs : p.h ∈ Icc (-p.h) p.h := ⟨by linarith [h.order],le_rfl⟩
  have he := h.rank hg hg' hn hnm hw hs
  rw [lower_self,sub_self,zero_sub] at he
  have hx : ‖pairLift p n k w - pairLift p m k' w‖ ≤
      2*inverseScale p * (n:ℝ)^(-2:ℝ) := by
    rw [pairLift_apply hw,pairLift_apply (hnm.ball hw),basePair,basePair,pt_sub,sub_self,
      pt_fast_norm]
    exact he
  have hu := h.derivative_tail hg' hw.2 hs z hn
  dsimp only at hu
  rw [lower_self,sub_self,zero_sub] at hu
  have hi := h.derivative_diff hg hg' hnm hw.2 hw.2 z hz
  refine hi.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left hu zero_le_two)) ?_)
  exact le_of_eq (by unfold rootRankLip; ring)

theorem seed_sub (p : Data) (e : ℝ) (A : ℝ → ℝ) (k k' : Critical) (w w' : W) :
    seed p e A k w - seed p e A k' w' =
      pt (baseField p k w - baseField p k' w') (ext (w-w')) := by
  rw [seed,seed,pt_sub,add_sub_add_right_eq_sub,show ext (w-w') = ext w-ext w' from
    extLI.map_sub _ _]
  rfl

theorem translated_sub (p : Data) (e : ℝ) (k k' : Critical) (w w' : W) :
    translated p k e w - translated p k' e w' =
      pt (baseField p k w - baseField p k' w') (ext (w-w')) := by
  rw [translated,translated,pt_sub,add_sub_add_right_eq_sub,atBase_sub]
  rfl

namespace RootDomain
variable (h : RootDomain p δ)
include h

theorem seed_rank (hg : EntranceData p n k) (hg' : EntranceData p m k') (hn : 0 < n)
    (hnm : Subrank n m) (hw : w ∈ ballN n (2*p.r)) (hs : s ∈ Icc (-p.h) p.h)
    (e : ℝ) (A : ℝ → ℝ) :
    ‖obs p s (seed p e A k w - seed p e A k' w)‖ ≤
      2*inverseScale p * (n:ℝ)^(s-p.h-2) := by
  rw [seed_sub,sub_self,ext_zero,obs,pt_fst,pt_snd,show lower p s 0 = 0 from
    (lowerCL hs.2).map_zero,pt_fast_norm]
  exact h.rank hg hg' hn hnm hw hs

theorem seed_lip (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r))
    (hw' : w' ∈ ballN n (2*p.r)) (hs : s ∈ Icc (-p.h) p.h) (e : ℝ) (A : ℝ → ℝ) :
    ‖obs p s (seed p e A k w - seed p e A k w')‖ ≤
      (rootLip p+1) * ‖lower p s (ext (w-w'))‖ := by
  rw [seed_sub,obs,pt_fst,pt_snd,add_mul,one_mul]
  exact (norm_pt_le _ _).trans (add_le_add_left (h.lip_order hg hw hw' hs) _)

theorem raw_rank (hg : EntranceData p n k) (hg' : EntranceData p pde k') (hn : 0 < n)
    (hw : ‖w‖ < 2*p.r) (hs : s ∈ Icc (-p.h) p.h) (e : ℝ) :
    ‖obs p s (translated p k e (clip n w) - translated p k' e w)‖ ≤
      (2*inverseScale p + (rootLip p+1) * lengthFactor p * ‖w‖) * rankRate p s n := by
  have hl := one_pos.trans_le h.lip
  have hm := inverseScale_pos h.length
  have hi := h.seed_rank hg hg' hn (.top _) (clip_mem_ballN n hw) hs e 0
  have hj := h.seed_lip hg' ((Subrank.top n).ball (clip_mem_ballN n hw))
    ⟨clip_pde _,hw⟩ hs e 0
  have ht : ‖lower p s (ext (clip n w-w))‖ ≤ lengthFactor p * (n:ℝ)^(s-p.h)*‖w‖ := by
    rw [show ext (clip n w-w) = ext (clip n w)-ext w from extLI.map_sub _ _,
      ext_clip,lower_sub p hs.2,norm_sub_rev,← lower_sub p hs.2]
    refine (lower_tail_estimate p hs.2 _ _).trans ?_
    rw [norm_ext]
    exact mul_le_mul_of_nonneg_right (weight_to_power h.length hs hn) (norm_nonneg _)
  rw [translated_sub,← seed_sub p e 0,obs_sub p hs.2]
  rw [obs_sub p hs.2] at hi hj
  have hu : (n:ℝ)^(s-p.h-2) ≤ (n:ℝ)^(s-p.h) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (obs p s (seed p e 0 k' (clip n w))) _).trans ?_
  rw [rankRate,add_mul]
  exact add_le_add (hi.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    ((hj.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq (by ring))

end RootDomain

end FoldManifolds

