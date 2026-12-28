module
public import Solution.OrdersUp.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All finite spatial orders for the actual starting fields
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

namespace SmoothBox
variable (h : SmoothBox p l K b C) (hd : RootDomain p δ) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
include h hd hπ hB

theorem elliptic_energy (d : ℕ) :
    ∃ U : ℝ → ℝ, Moderate p U ∧
      ∀ e n κ, EntranceData p n κ → ∀ u ∈ ballN n (2*p.r), low p e u = u →
        UpPair p d (U e) (basePair p κ u) := by
  induction d with
  | zero =>
    refine ⟨_,Moderate.const hB (boxEnergy b),fun e n k hg u hu _ => ?_⟩
    have hh := (h.base hd hg hu).squares h.alg.1
    exact ⟨(rise_zero p _).mono hh.1,(rise_zero p _).mono hh.2⟩
  | succ d ih =>
    obtain ⟨U,hU,hv⟩ := ih
    obtain ⟨m,H,hm,hH⟩ := h.toCutDomain.up_budget d
    have hi := (hU.plus hU hB).comp_cost hB m H (p.h+d)
    have hf := ((Moderate.const hB (boxEnergy b)).plus
      ((Moderate.const hB 4).mul hi) hB).mul (Moderate.const hB (weightSum p))
    have hs := (Moderate.const hB 2).mul ((Moderate.const hB (p.b^2)).plus
      (((Moderate.weight hB).pow (d+1)).mul (Moderate.const hB ((2*p.r)^2))) hB)
    refine ⟨_,hf.plus hs hB,fun e n k hg u hu hl => ?_⟩
    have hx := h.base hd hg hu
    have hc := (hv e n k hg _ hu hl).compose h.order h.length h.alg hx hH.scalar.1 hm
    have he := (hg.elliptic _ hu).up hπ hc
      ((sq_le_sq.mpr ((coord_le _ _).trans (le_abs_self _))).trans (hx.squares h.alg.1).1)
    have hv := low_base p (d+1) hu.2 hl
    exact ⟨he.mono (le_add_of_nonneg_right hv.nn),hv.mono (le_add_of_nonneg_left he.nn)⟩

theorem seed_energy (d : ℕ) :
    ∃ U : ℝ → ℝ, Moderate p U ∧
      ∀ e n κ, EntranceData p n κ → ∀ u ∈ ballN n (2*p.r), low p e u = u →
        ∀ A : ℝ → ℝ, |A (past p e)| ≤ p.d → UpPair p d (U e) (seed p e A κ u) := by
  obtain ⟨U,hU,hv⟩ := h.elliptic_energy hd hπ hB d
  have hf := (Moderate.const hB 2).mul (hU.plus (Moderate.const hB ((2*p.d)^2)) hB)
  have hs := ((Moderate.weight hB).pow d).mul (Moderate.const hB ((2*p.r)^2))
  refine ⟨_,hf.plus hs hB,fun e n k hg u hu hl A ha => ?_⟩
  have ha' := (abs_sub _ _).trans
    (show |A (past p e)| + |ub p| ≤ 2*p.d by linarith [h.root])
  have hu' := ((hv e n k hg _ hu hl).fast.add (rise_flat p d (A (past p e)-ub p))).mono
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (sq_le_sq.mpr (ha'.trans (le_abs_self _))) _) zero_le_two)
  have hw := low_power _ d hu.2 hl
  exact ⟨hu'.mono (le_add_of_nonneg_right hw.nn),hw.mono (le_add_of_nonneg_left hu'.nn)⟩

end SmoothBox

end FoldManifolds

