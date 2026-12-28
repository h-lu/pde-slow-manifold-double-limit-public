module
public import Solution.Frequency.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selecting the high scale before the level and the observation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}

variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}

structure TurnControl (p : Data) (l : ℕ) (b C M N D₀ H L B e σ : ℝ) (j : ℕ) (U η ε : ℝ) :
    Prop extends TestRange p C D₀ L B e j where
  budget : TurnBudget p l b C M N D₀ H L B e j U
  exponent : 0 < σ
  margin : 1 ≤ σ*j
  rank : (j:ℝ) ≤ U
  freq : μ p j ≤ U
  small : η = smallTurn σ j
  room : U^32*η < ε
  unit_room : ε ≤ 1

structure TurnSample (p : Data) (l : ℕ) (b C M N D₀ H L B e σ : ℝ) (j : ℕ)
    (U η ε τ u : ℝ) : Prop extends TurnControl p l b C M N D₀ H L B e σ j U η ε where
  age : 1024*σ ≤ e*(u-τ)*μ p 1

namespace HighSequence
variable (h : HighSequence f₁ ε₁ ν)
include h

theorem prepare (g : ForceJets p l K b C M) (hs : Sections p) (N D₀ H : ℝ)
    (hσ : 0 < σ) (he : ε ∈ Ioc 0 1) :
    ∃ L B : ℝ, ∀ᶠ x in f₁, TurnControl p l b C M N D₀ H L B (ε₁ x) σ (ν x)
      (sizeCap σ (ν x)) (smallTurn σ (ν x)) ε := by
  obtain ⟨L,B,hL,hB,ht⟩ := h.tests hs g.length C D₀
  refine ⟨L,B,?_⟩
  filter_upwards [ht,h.budgets g N D₀ H hL hB hσ,
    (h.cast.const_mul_atTop hσ).eventually (eventually_ge_atTop 1),h.number.bound hσ,
    (h.mu p).bound hσ,(h.small hσ (by decide : 32 < 64)).eventually (eventually_lt_nhds he.1)]
    with x hx hb hm hj hf hr using ⟨hx,hb,hσ,hm,hj,hf,rfl,hr,he.2⟩

end HighSequence

namespace TurnControl
variable (g : TurnControl p l b C M N D₀ H L B e σ j U η ε)
include g

theorem small_pos : 0 < η := g.small.symm ▸ smallTurn_pos σ j

theorem cap : 1 ≤ U := le_trans (by norm_num) g.budget.large

theorem tiny (hm : m ≤ 32) : U^m*η < ε :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.cap hm) g.small_pos.le) g.room

theorem short : η < ε := by simpa only [pow_zero,one_mul] using g.tiny (Nat.zero_le _)

theorem sample (ha : 1024*σ ≤ e*(u-τ)*μ p 1) :
    TurnSample p l b C M N D₀ H L B e σ j U η ε τ u := ⟨g,ha⟩

end TurnControl

namespace TurnSample
variable (g : TurnSample p l b C M N D₀ H L B e σ j U η ε τ u)
include g

theorem elapsed : TurnAge p e τ u σ j := ⟨g.exponent,g.age,g.large,g.margin⟩

theorem long : layerTime p e j ≤ u-τ := g.elapsed.long g.toHighZone

theorem square_small : turnSize p e τ u j ≤ η^2 := by
  have hb := (mul_le_mul_of_nonneg_left g.elapsed.rank
    (by linarith only [g.margin] : 0 ≤ σ*j))
  rw [g.small,smallTurn,← Real.exp_nat_mul]
  exact g.elapsed.decay.trans (Real.exp_le_exp.mpr (by push_cast; linarith only [hb,g.margin]))

theorem minuscule (hm : m ≤ 32) : U^m*turnSize p e τ u j ≤ η := by
  have := g.budget.pos
  exact (mul_le_mul_of_nonneg_left g.square_small (by positivity : 0 ≤ U^m)).trans
    (by rw [sq,← mul_assoc]; exact mul_le_of_le_one_left g.small_pos.le ((g.tiny hm).le.trans g.unit_room))

theorem amplitude : turnSize p e τ u j ≤ η := g.small.symm ▸ g.elapsed.small

theorem input (hm : m ≤ 32) : U^m*turnSize p e τ u j < ε :=
  (g.minuscule hm).trans_lt g.short

theorem short_input : U*turnSize p e τ u j < ε := by
  simpa only [pow_one] using g.input (by decide : 1 ≤ 32)

end TurnSample

end FoldManifolds
