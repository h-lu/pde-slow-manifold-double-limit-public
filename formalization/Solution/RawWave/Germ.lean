module
public import Solution.RawWave.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An arbitrarily steep pure label variation in the infinite-dimensional germ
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

theorem primary_label (g' : WitnessPulse p n l K b C M e 0 T δ N D₀ H A k i j Y L B u) :
    ∃ z : W,
      ‖labelDiff (bare p n e 0 (A 0) k) u (turnSize p e 0 u j • modeLabel i) z -
        singlePair (beat i j) 1 0‖ ≤ turnLoss U η := by
  let a := turnSize p e 0 u j
  let P := labelDiff (bare p n e 0 (A 0) k) u (a • modeLabel i)
  have ha := turnSize_pos p e 0 u j
  have he := h.small_pos
  have hb := h.budget.pos
  have ho := h.observe (t := u) (by rw [sub_self,abs_zero]; positivity) h.later
  refine g'.realize h.budget ha (h.small_label h.radius) (h.seed_room h.support)
    (h.full_room h.band) h.amplitude ho (by simp : |(1:ℝ)| ≤ 1)
      (by simp : |(0:ℝ)| ≤ 1) (D' := P) ?_ ?_
  · exact ⟨modeLabel j,by
      change ‖P _-P _‖ ≤ _
      rw [sub_self,norm_zero]; positivity⟩
  by_cases hm : beat i j = 0
  · exact Or.inl ⟨hm,rfl⟩
  exact Or.inr ⟨modeLabel (beat i j),by
    rw [partnerColumn,ite_eq_right hm]
    change ‖P _-P _‖ ≤ _
    rw [sub_self,norm_zero]; positivity⟩

theorem input_small (i : ℕ) : ‖turnSize p e 0 u j • modeLabel i‖ < r := by
  rw [mode_smul_norm _ (turnSize_pos _ _ _ _ _).le]
  exact h.amplitude.trans_lt (h.short.trans_le h.small_radius)

include g d₀ g₀ in
theorem steep (hk : keeps n j) :
    ∃ w : W, ‖w‖ < r ∧ ∃ z m, ‖labelDiff (bare p n e 0 (A 0) k) u w z-singlePair m 1 0‖ ≤ turnLoss U η := by
  obtain ⟨i,Y,hy⟩ := g.witness d₀ g₀ h.toTestRange hk (Ioo_subset_Icc_self h.reference) h.long
  obtain ⟨z,hz⟩ := h.primary_label hy
  exact ⟨_,h.input_small i,z,_,hz⟩

end RawScale

theorem WaveReserve.turn_at_entry (h : WaveReserve p l K b C M e 0 s T δ₀ A)
    (g₀ : RootStability p δ N) (hg : EntranceData p pde k) : RawColumnsTurn p k e := by
  obtain ⟨D₀,H,d₀⟩ := h.toForceJets.cubic
  have g : WaveLaunch p pde l K b C M e 0 T δ A k :=
    ⟨h.toWaveWindow,g₀.toRootDomain,hg⟩
  intro R hR
  refine Eventually.frequently ?_
  filter_upwards [Ioc_mem_nhdsGT h.time] with u hu
  intro he
  obtain ⟨r,hr,he'⟩ := Metric.eventually_nhds_iff.mp he
  have hR' : 0 < R+1 := by positivity
  obtain ⟨j,L,B,σ,U,η,ε,hs⟩ := (h.scales g₀.sections g₀.radius hu hr
    (one_div_pos.mpr hR') 0 N D₀ H).exists
  obtain ⟨w,hw,z,m,hz⟩ := hs.steep g d₀ g₀ (Or.inl rfl)
  rw [h.origin] at hz
  exact he' (by rw [dist_zero_right]; exact hw : dist w 0 < r)
    ⟨z,fast_turn hz hR.le (by
      rw [mul_comm]; exact (lt_div_iff₀ hR').mp hs.loss)⟩

end FoldManifolds
