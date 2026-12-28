module
public import Solution.Lower.Adjusted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two nearly spanning PDE starting columns at the inverse entrance label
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
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}


structure LevelTest (p : Data) (l : ℕ) (b C M N D₀ H L B e σ : ℝ) (j : ℕ)
    (U η ε u T : ℝ) (A : ℝ → ℝ) : Prop extends
    TurnSample p l b C M N D₀ H L B e σ j U η ε (past p e) u where
  last_row : j+1 = J p e
  reference : u ∈ Ioc 0 T
  later : u+ε ≤ T
  radius : ε ≤ p.r/4
  support : ε ≤ p.d
  band : ∀ t ∈ Icc (past p e) T, |A t|+ε ≤ p.d
  loss : turnLoss U η ≤ 1

namespace LevelTest
variable (g : LevelTest p l b C M N D₀ H L B e σ j U η ε u T A)
include g

theorem seed_small : turnSize p e (past p e) u j < p.r := by
  linarith only [g.amplitude,g.short,g.radius,turnSize_pos p e (past p e) u j]

theorem input_room : U*turnSize p e (past p e) u j < p.r/4 :=
  g.short_input.trans_le g.radius

variable (q : WitnessPulse p pde l K b C M e (past p e) T δ N D₀ H A k i j Y L B u)
include q

theorem entry_span : 0 ∈ Icc (past p e) T :=
  ⟨q.start.2,g.reference.1.le.trans g.reference.2⟩

theorem entry_bound :
    ‖entryWave p e A k i (turnSize p e (past p e) u j)‖ ≤ U*turnSize p e (past p e) u j := by
  rw [entryWave,norm_smul,modeLabel_norm,mul_one,Real.norm_eq_abs]
  exact q.entry_size q.stable (g.entry_span q) g.budget (turnSize_pos _ _ _ _ _).le i

theorem adjusted (hs : StartChart p pde e φ k f) (he : φ (past p e) = A (past p e))
    (hg : EntryGraph p pde e D₁ k f)
    (hw : SampleAt p pde e f (entryWave p e A k i (turnSize p e (past p e) u j)) v t P) :
    let a := turnSize p e (past p e) u j
    ‖activeLow p pde e v-a • modeLabel i‖ ≤ 4/3*(U*a^2) := by
  intro a
  have hi : i < J p e := by rw [← g.last_row]; exact Nat.lt_succ_of_le q.near.below
  have ha : 0 < a := turnSize_pos _ _ _ _ _
  have hr := q.domain.radius
  have hx : ‖entryWave p e A k i a‖ < p.r/2 :=
    (g.entry_bound q).trans_lt (g.input_room.trans (by linarith))
  refine (hw.low_error hg hx ((mode_smul_norm a ha.le _).trans_lt g.seed_small)
    (wave_low q.first hi a)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [norm_sub_rev]
  exact q.entry_error q.stable (g.entry_span q) g.budget hs he q.first hi
    ⟨ha.le,by linarith [show a < p.r from g.seed_small]⟩

set_option maxHeartbeats 500000 in
theorem base_covers (hs : StartChart p pde e φ k f) (he : φ (past p e) = A (past p e))
    (hg : EntryGraph p pde e D₁ k f)
    (hw : SampleAt p pde e f (entryWave p e A k i (turnSize p e (past p e) u j)) v t P)
    (ht : |t-u| ≤ U^8*turnSize p e (past p e) u j) :
    CoversRow (baseColumn p pde e f (par t v)) (beat i j) (turnLoss U η) := by
  let a := turnSize p e (past p e) u j
  have ha : 0 < a := turnSize_pos _ _ _ _ _
  have hr := q.domain.radius
  have h₁ : a < 2*p.r := g.small_label (by linarith [g.radius])
  have h₂ := mode_smul_norm a ha.le i
  have hh := g.observe ht g.later
  have hx : t ∈ Ioo (past p e) (last p e) := Ioo_subset_Ioo_right q.endTime.2 hh.time
  have hy := Ioo_subset_Icc_self hx
  have hc := (activeLow_mem pde e hw.point.2).1.2
  have hl := g.adjusted_change q.toWaveLaunch q.stable hh.time hc (h₂.trans_lt h₁)
    (show a = _ from rfl) (g.adjusted q hs he hg hw)
  have hj : j < J p e := g.last_row ▸ Nat.lt_succ_self _
  refine q.covers g.budget ha h₁ (g.seed_room g.support) (g.full_room g.band)
    g.amplitude hh ?_ ?_
  · refine ⟨par 0 (modeLabel j),?_⟩
    rw [hs.direction q.toWaveLaunch he hy hw.point.2 (kept_mode_low q.second q.right hj)]
    exact hl j
  unfold partnerColumn
  split
  · refine ⟨par 1 0,?_⟩
    rw [hs.velocity q.toWaveLaunch he hx hw.point.2]
    refine g.adjusted_time q.toWaveLaunch q.stable hh.time hc (h₂.trans_lt h₁) rfl
      ((activeLow_norm _ _ _ _).trans (hw.size.trans (mul_le_mul_of_nonneg_left
        (g.entry_bound q) (by norm_num)))) h₂ ?_ ?_
    · rw [g.last_row]; exact (activeLow_mem pde e hw.point.2).2
    rw [g.last_row]
    exact wave_low q.first (q.near.below.trans_lt hj) _
  next hm =>
    have hm' : beat i j < J p e := by have := q.near.beat_le; have := q.near.large; omega
    refine ⟨par 0 (modeLabel (beat i j)),?_⟩
    rw [hs.direction q.toWaveLaunch he hy hw.point.2
      (kept_mode_low (Nat.pos_of_ne_zero hm) q.difference_kept hm')]
    exact (hl _).trans (mul_le_of_le_one_right (mul_nonneg g.budget.pos.le g.small_pos.le)
      (g.amplitude.trans (g.short.le.trans g.unit_room)))

end LevelTest

end FoldManifolds

