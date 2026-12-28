module
public import Solution.QuadTube.Initial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast and slow bounds up to the true fixed-label exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}

namespace LowStart
variable (g : LowStart p n e φ κ₀ c Y)
include g

theorem initial_slow : sPart Y (past p e) = ext c := by rw [sPart,g.seed_at,seed,pt_snd]

theorem initial_fast :
    (Y (past p e)).fst = baseDev p n κ₀ c + flat (φ (past p e)) := by
  rw [g.seed_at,seed,pt_fst,baseDev,baseLift_apply g.room,baseField,
    show flat (φ (past p e)-ub p) = flat (φ (past p e))-flat (ub p) from flatLI.map_sub _ _]
  abel

theorem slow_branch (h : SlowBox p e a) (hr : ‖c‖ ≤ p.d/2) :
    SlowBranch p n e a (past p e) (last p e) (sPart Y) := by
  apply h.branch le_rfl le_rfl g.evolution
  change ‖sPart Y _‖ ≤ _
  rwa [g.initial_slow,norm_ext]

theorem quad_orbit (h : QuadStep p e R A) (hφ : |φ (past p e)| + 3*R - past p e < A)
    (h₀ : RootDomain p δ) (hb : SlowBox p e a) (hc : ‖c‖ ≤ R)
    (hu : u ∈ stepInterval p e) (hs : ∀ t ∈ Icc 0 u, aMean (Y t) ≤ p.ρ) :
    QuadOrbit p e R A u Y := by
  have ht := g.slow_branch hb (by linarith [h.margin])
  have hw (t : ℝ) (hr : t ∈ Icc (past p e) u) : ‖(Y t).snd‖ ≤ 2*R := by
    have hd := (ht.change (hb.zero_branch n) hb).uniform hb le_rfl le_rfl
      (Icc_subset_Icc_right hu.2 hr)
    rw [sub_zero,g.initial_slow,norm_ext] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hd := (h.toQuadCase.entry_deviation h₀ g.branch g.room.2
    ((mul_le_mul_of_nonneg_left hc h.toQuadCase.loss_nn).trans h.loss)).trans
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3))
  have hh : |aMean (Y (past p e))| - past p e < A := by
    rw [aMean,g.initial_fast,lp.coeFn_add,Pi.add_apply]
    refine lt_of_le_of_lt (sub_le_sub_right (abs_add_le _ _) _) ?_
    simp
    linarith [(coord_le _ 0).trans hd]
  have hq : ‖Q (Y (past p e)).fst‖ ≤ 3*R := by
    rw [g.initial_fast,Q_add,Q_flat,add_zero]
    exact (norm_Q_le _).trans hd
  have hy := g.evolution.restrict le_rfl hu.1 hu.2
  obtain ⟨F,hF,hfr⟩ := hy
  exact ⟨h,hu,hF.2.1,fun t ht => h.control hb.cut hu.2 ⟨F,hF,hfr⟩ hw hh hq hs ht,
    fun t ht => ⟨(hfr _ ht).1.2,hw t ht⟩⟩

end LowStart

end FoldManifolds

