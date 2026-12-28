module
public import Solution.OrdersUp.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Faster than any power of rank at the same time and the same starting label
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

namespace LowStart
variable (h : LowStart p n e A κ u Y) (h' : LowStart p pde e A κ' u Z) (hn : 0 < n)
  (hπ : p.L = Real.pi)
include h h' hn hπ

theorem same_seed (hd : RootDomain p δ) (hx : UpPair p d D₀ (basePair p κ' u)) :
    ‖Y (past p e)-Z (past p e)‖ ≤ 2*(1+D₀)/(n:ℝ)^d := by
  have hi := hd.compare (h.branch.elliptic _ h.room) (h'.branch.elliptic _ h'.room) (.top n)
    (hd.inside h.branch h.room) (hd.inside h'.branch h'.room)
    (s := p.h) ⟨by linarith [hd.order],le_rfl⟩
  simp only [lower_self,sub_self,norm_zero,mul_zero,zero_add] at hi
  rw [h.seed_at,h'.seed_at,seed_sub,sub_self,ext_zero,pt_fast_norm,mul_div_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_left (hx.fast.tail hπ hn) zero_le_two)

theorem same_time (g : ForceJets p l K b C M) (hd : RootDomain p δ)
    (hx : UpPair p d D₀ (basePair p κ' u)) (hv : HigherForce p d V)
    (ht : t ∈ stepInterval p e) :
    ‖Y t-Z t‖ ≤ flowCost p l b C e *
      (2*(1+D₀)+stepLength p e*(2*(1+V e))) / (n:ℝ)^d := by
  have h₀ := (hv h' _ ht).fast.nn
  have he := h.ep
  have hq := (h.evolution.evolution.full.difference h'.evolution.evolution).stability he.1.le
    g.lip_nonneg (B := 2*(1+V e)/(n:ℝ)^d) (by positivity)
    (fun s hs => by
      simp only [Pi.sub_apply]
      rw [add_comm]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (cutForce p n e s (Z s)) _).trans
        (add_le_add (g.strong he hs n _ _) ?_)
      rw [norm_sub_rev,← (Subrank.top n).cutForce]
      exact (hv h' s hs).tail hπ hn) ht
  simp only [Pi.sub_apply] at hq
  have hL := g.stepLength_pos he
  refine hq.trans ((mul_le_mul (g.le_cost ht) (add_le_add_left (h.same_seed h' hn hπ hd hx) _)
    (add_nonneg (norm_nonneg _) (mul_nonneg hL.le (by positivity)))
    (flowCost_pos _ _ _ _ _).le).trans_eq ?_)
  unfold stepLength
  ring

end LowStart

def HighRank (p : Data) (d : ℕ) (U : ℝ → ℝ) :=
  ∀ {n e A κ κ' u Y Z}, LowStart p n e A κ u Y → LowStart p pde e A κ' u Z →
    0 < n → ∀ t ∈ stepInterval p e, ‖Y t-Z t‖ ≤ U e / (n:ℝ)^d

theorem SmoothBox.all_ranks (h : SmoothBox p l K b C) (g : ForceJets p l K b C M)
    (hd : RootDomain p δ) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B) (d : ℕ) :
    ∃ U, Moderate p U ∧ HighRank p d U := by
  obtain ⟨U,hU,hv⟩ := h.higher g hd hπ hB d
  obtain ⟨V,hV,hf⟩ := hv.force hU h.toCutDomain hB
  obtain ⟨W₀,hW,hw⟩ := h.elliptic_energy hd hπ hB d
  have ht := entry_frequency hB
  have h₁ := (Moderate.const hB 2).mul ((Moderate.const hB 1).plus hW hB)
  have h₂ := (Moderate.const hB 2).mul ((Moderate.const hB 1).plus hV hB)
  have h₃ := h₁.plus (Moderate.mul (ht.length g) h₂) hB
  refine ⟨_,Moderate.mul (ht.flow g) h₃,?_⟩
  intro n e A k k' u Y Z hy hz hn t hx
  exact hy.same_time hz hn hπ g hd (hw _ _ _ hz.branch _ hz.room hz.finite) hf hx

end FoldManifolds

