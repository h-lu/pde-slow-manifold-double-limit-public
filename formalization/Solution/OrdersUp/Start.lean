module
public import Solution.OrdersUp.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induction in spatial order with constants uniform over the whole starting ball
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

theorem SmoothBox.higher (h : SmoothBox p l K b C) (g : ForceJets p l K b C M)
    (hd : RootDomain p δ) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (d : ℕ) :
    ∃ U, Moderate p U ∧ HigherStart p d U := by
  have hm := (Moderate.mass g hB δ).pow 2
  induction d with
  | zero =>
    refine ⟨_,hm,?_⟩
    intro n e A k u Y h₀ t ht
    exact (UpPair.initial p _).mono (pow_le_pow_left₀ (norm_nonneg _)
      (h₀.size h.toCutDomain hd ht) _)
  | succ d ih =>
    obtain ⟨U,hU,hv⟩ := ih
    obtain ⟨V,hV,hf⟩ := hv.force hU h.toCutDomain hB
    obtain ⟨W₀,hW,hw⟩ := h.seed_energy hd hπ hB (d+1)
    have hc := hm.plus (((Moderate.const hB 4).mul hV).mul ((Moderate.reciprocal hB).pow 2)) hB
    refine ⟨_,(Moderate.const hB 2).mul
      (hW.plus (hc.mul (Moderate.const hB (weightSum p))) hB),?_⟩
    intro n e A k u Y h₀ t ht
    refine h₀.evolution.evolution.up hπ ⟨h₀.ep.1,h₀.unit⟩ ?_ (hf h₀) ht
      (pow_le_pow_left₀ (norm_nonneg _) (h₀.size h.toCutDomain hd ht) _)
    rw [h₀.seed_at]
    exact hw e n k h₀.branch _ h₀.room h₀.finite A h₀.scalar

theorem UpPair.tail (h : UpPair p d D₀ v) (hπ : p.L = Real.pi) (hn : 0 < n) :
    ‖v - restrictPair n v‖ ≤ 2*(1+D₀)/(n:ℝ)^d := by
  refine (pair_norm_le _).trans ?_
  rw [WithLp.sub_fst,WithLp.sub_snd,restrictPair_apply,pt_fst,pt_snd,two_mul,add_div]
  exact add_le_add (h.fast.tail hπ hn) (h.slow.tail hπ hn)

end FoldManifolds

