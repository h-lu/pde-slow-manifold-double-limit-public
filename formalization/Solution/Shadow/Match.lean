module
public import Solution.Shadow.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identifying the adjusted solution with the prescribed orbit from the entrance graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}
variable {A : ℝ → E → E} {I : X → X} {V : ℝ → Twin} {x₁ x₂ : Twin}
variable {γ : ℝ} {k : Critical} {z₀ : W}

def centeredEntry (u : X) (w : W) := pt u (ext w)

theorem leaf_center (hg : GraphLeaf p n e m w) :
    (leaf m w - meanPath p e) 0 = centeredEntry (Hgraph m w) w := by
  rw [Pi.sub_apply,hg.initial,meanPath,clock,mul_zero,sub_zero,pt_sub,sub_zero,
    atBase,vOf,add_sub_cancel_left]
  rfl

theorem GraphLeaf.centered_unique (hg : GraphLeaf p n e m w)
    (h : CutDomain p l K b C) (he : 0 ≤ e) (hT : T ≤ horizon p e) (hz : Extended p n e 0 T Z)
    (hi : Z 0 = centeredEntry (Hgraph m w) w) :
    EqOn Z (leaf m w-meanPath p e) (Icc 0 T) :=
  hz.unique h.order h.length h.cutoff h.scale he
    (hg.extended.restrict le_rfl hz.evolution.1 hT) (hi.trans (leaf_center hg).symm)

theorem center_recovers (hx : fluc n x) (hw : w ∈ ballN n (p.r/4))
    (hs : ‖x.snd‖ ≤ p.r/4)
    (hi : x.fst = mismatch n m w X₀ x.snd) (hu : P n X₀ = X₀)
    (h : LipschitzEntrance p n e H m) :
    centeredEntry X₀ w - x = centeredEntry (Hgraph m (moved n w x.snd)) (moved n w x.snd) := by
  have hg := h.leaves _ (moved_active hw hs)
  rw [mismatch,P_sub,hu,hg.retained] at hi
  refine pt_ext (show X₀-x.fst = _ from by rw [hi,sub_sub_cancel]; rfl) ?_
  change ext w - x.snd = ext (moved n w x.snd)
  rw [moved,hx.1.2,show ext (w-tail x.snd) = ext w - ext (tail x.snd) from
    extLI.map_sub _ _,ext_tail,Q,P_one,show x.snd 0 = 0 from hx.2,flat_zero,sub_zero]

structure EarlyMatch (p : Data) (n : ℕ) (e a L N T : ℝ) (m : Frame)
    (Y : Path) (w : W) (u : X) (z : W) : Prop where
  active : z ∈ ballN n (p.r/2)
  adjust : ‖z-w‖ ≤ shadowFactor p a N * Real.sqrt e * (L/a * ‖u-Hgraph m w‖)
  bound : ∀ t ∈ Icc 0 T,
    ‖Y t - leaf m z t‖ ≤ 2*Real.exp (-(a/2)*t)*(L/a * ‖u-Hgraph m w‖)

theorem AdjustmentStep.match_orbit (q : AdjustmentStep p l K b C M a L H σ R e α)
    (ht : Icc 0 T ⊆ stepInterval p e) (hT : T ≤ horizon p e)
    (hY : Extended p n e 0 T (Y-meanPath p e))
    (hf : ∀ t ∈ Icc 0 T, Attracting p e a L R t ((Y-meanPath p e) t))
    (hg : LipschitzEntrance p n e H m) (hw : w ∈ ballN n (p.r/4))
    (hu : P n X₀ = X₀) (hy : Y 0 = pt X₀ (atBase p w)) (hd : ‖X₀-Hgraph m w‖ ≤ a/L*R) :
    ∃ z, EarlyMatch p n e a L (shadowCost p l b C σ) T m Y w X₀ z := by
  let I := mismatch n m w X₀
  have hi : I 0 = X₀-Hgraph m w := hg.mismatch_zero hw hu
  have hm := q.problem ht hY hf hg hw X₀
  obtain ⟨Z,hz⟩ := hm.solve (hi.symm ▸ hd : ‖I 0‖ ≤ a/L*R)
    (fun x => P_idem _ _) q.weight q.force.toCutDomain q.parameter ht hY
  let x := (Y-meanPath p e) 0 - Z 0
  let z := moved n w x.snd
  have he := left_mem_Icc.mpr hY.evolution.1
  have hx : fluc n x := (hY.fluc he).sub (hz.solves.fluc he)
  have hslow := hz.slow
  rw [hg.mismatch_zero hw hu] at hslow
  have hR : L/a * ‖X₀-Hgraph m w‖ ≤ R := by
    rw [div_mul_eq_mul_div,div_le_iff₀ q.scale]
    rw [div_mul_eq_mul_div,le_div_iff₀ q.split.upper_pos] at hd
    linarith
  have hr : ‖x.snd‖ ≤ p.r/4 := by
    have hh := mul_le_mul_of_nonneg_right q.split.small
      (mul_nonneg (div_pos q.split.upper_pos q.scale).le (norm_nonneg (X₀-Hgraph m w)))
    exact hslow.trans (by linarith [q.graph,q.radius])
  have ha := moved_active hw hr
  have h₀ : (Y-meanPath p e) 0 = centeredEntry X₀ w := by
    rw [Pi.sub_apply,hy,meanPath,clock,mul_zero,sub_zero,pt_sub,sub_zero,atBase,vOf,add_sub_cancel_left]
    rfl
  have hj : Z 0 = centeredEntry (Hgraph m z) z := by
    have h₁ := center_recovers hx hw hr hz.input hu hg
    exact (show Z 0 = centeredEntry X₀ w-x by unfold x; rw [h₀,sub_sub_cancel]).trans h₁
  have hv := (hg.leaves _ ha).centered_unique q.force.toCutDomain q.parameter.1.le hT hz.solves hj
  refine ⟨z,ha,?_,fun t hh => ?_⟩
  · have hi := moved_distance n w x.snd 0
    rw [show moved n w 0 = w by simp [moved],sub_zero] at hi
    exact hi.trans hslow
  · have hi := hz.dist t hh
    rw [hv hh,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right,hg.mismatch_zero hw hu] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg q.split.low) hh.1))
      (by norm_num)) (mul_nonneg (div_pos q.split.upper_pos q.scale).le (norm_nonneg _)))

end FoldManifolds
