module
public import Solution.RawWave.Germ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of two finite ranks with independently sampled observation times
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

namespace RawScale
variable (h : RawScale p l b C M N D₀ H L B e σ j U η ε u T r D₂ θ A)
  (g : WaveLaunch p n l K b C M e 0 T δ A k)
  (d₀ : CubicForces p l K b C M D₀ H) (g₀ : RootStability p δ N)
include h

theorem large_plane (g' : WitnessPulse p n l K b C M e 0 T δ N D₀ H A k i j Y L B u)
    (hP : FreePlane p n e 0 (A 0) k (turnSize p e 0 u j • modeLabel i) t P)
    (ht : |t-u| ≤ U^8*turnSize p e 0 u j) :
    CoversRow P (beat i j) (turnLoss U η) := by
  have ha := turnSize_pos p e 0 u j
  have he := h.small_pos
  have hb := h.budget.pos
  refine g'.covers h.budget ha (h.small_label h.radius) (h.seed_room h.support)
    (h.full_room h.band) h.amplitude (h.observe ht h.later) ?_ ?_
  · exact ⟨_,by rw [hP.mode g'.second g'.right,sub_self,norm_zero]; positivity⟩
  obtain ⟨v,hv⟩ := hP.partner g'.difference_kept
  exact ⟨v,by rw [hv,sub_self,norm_zero]; positivity⟩

theorem sample_time {F : ℕ → W → ℝ}
    (hf : ∀ n w, ‖w‖ < r → |F n w-u| ≤ D₂*‖w‖) (n i : ℕ) :
    |F n (turnSize p e 0 u j • modeLabel i)-u| ≤ U^8*turnSize p e 0 u j := by
  refine (hf n _ (h.input_small i)).trans ?_
  rw [mode_smul_norm _ (turnSize_pos _ _ _ _ _).le]
  exact mul_le_mul_of_nonneg_right h.slip (turnSize_pos _ _ _ _ _).le

include d₀ g₀ in
theorem finite_turn {κ : ℕ → Critical} {F : ℕ → W → ℝ}
    (gw : ∀ n, WaveLaunch p n l K b C M e 0 T δ A (κ n))
    (ha : A 0 = ai p e) (hf : ∀ n w, ‖w‖ < r → |F n w-u| ≤ D₂*‖w‖)
    (hm : 0 < m) (hj : m+2 ≤ j) :
    ∃ w, ‖w‖ < r ∧
      turns (sampledColumns (fun n => uncorrected p n e (κ n)) F m w)
        (sampledColumns (fun n => uncorrected p n e (κ n)) F (j+1) w) θ := by
  obtain ⟨i,Y,hy⟩ := (gw (j+1)).witness d₀ g₀ h.toTestRange
    (Or.inr (Nat.lt_succ_self _)) (Ioo_subset_Icc_self h.reference) h.long
  let w := turnSize p e 0 u j • modeLabel i
  have hw : ‖w‖ < 2*p.r := by
    unfold w
    rw [mode_smul_norm _ (turnSize_pos _ _ _ _ _).le]
    exact h.small_label h.radius
  have hw₁ : clip (j+1) w = w := mode_clip _ hy.first hy.left
  have hw₂ : clip m w = 0 :=
    mode_omitted _ hy.first (not_or.mpr ⟨hm.ne',by have := hy.near.close; omega⟩)
  have ht (n) := h.observe (h.sample_time hf n i) h.later
  obtain ⟨hQ,hQ'⟩ := (gw (j+1)).raw_plane ha (show w ∈ ballN (j+1) (2*p.r) from ⟨hw₁,hw⟩)
    (Nat.succ_pos _) (ht (j+1)).time
  obtain ⟨hP,hP'⟩ := (gw m).raw_plane ha (zero_mem_ballN m
    (by linarith [g₀.radius] : 0 < 2*p.r)) hm (ht m).time
  refine ⟨w,h.input_small i,?_⟩
  unfold sampledColumns
  rw [hw₁,hw₂]
  exact ((gw m).normal_origin hP' (ht m).time (beat i j)).turns le_rfl hP hQ
    (h.large_plane hy hQ' (h.sample_time hf (j+1) i)) (by rw [zero_add]; exact h.loss)

end RawScale

theorem WaveReserve.finite_turns (h : WaveReserve p l K b C M e 0 s T δ₀ A)
    (g₀ : RootStability p δ N) {κ : ℕ → Critical} (hg : ∀ n, EntranceData p n (κ n)) :
    FiniteTurns (fun n => uncorrected p n e (κ n)) s := by
  intro u hu D₂ _ r hr F hf m hm
  obtain ⟨D₀,H,d₀⟩ := h.toForceJets.cubic
  have gw (n : ℕ) : WaveLaunch p n l K b C M e 0 T δ A (κ n) :=
    ⟨h.toWaveWindow,g₀.toRootDomain,hg n⟩
  obtain ⟨j,hj,L,B,σ,U,η,ε,hs⟩ := ((eventually_ge_atTop (m+2)).and
    (h.scales g₀.sections g₀.radius hu hr (by norm_num : (0:ℝ) < 1/2) D₂ N D₀ H)).exists
  exact ⟨j+1,by omega,hs.finite_turn d₀ g₀ gw h.origin (fun n w hw => (hf n w hw).2) hm hj⟩

end FoldManifolds

