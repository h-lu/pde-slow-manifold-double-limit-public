module
public import Solution.Lower.Location
public import Solution.Waves.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common homogeneous reference time at every physical level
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


theorem first_le_of_common {F G : ℝ → ℝ} (h₁ : First F 0 t α) (h₂ : First G 0 u α)
    (hh : ∀ s ∈ Icc 0 t, s ≤ u → F s = G s) : t ≤ u := by
  by_contra! h
  exact (h₁.2.2 u ⟨h₂.1,h⟩).ne ((hh u ⟨h₂.1,h.le⟩ le_rfl).trans h₂.2.1)

theorem Anchored.reference (ha : Anchored p S e f) (hg : EntryGraph p n e C k f)
    (hp : Physical p n (hitFrame f)) (hr : 0 < p.r) (hα : α ∈ Icc 0 p.ρ) :
    flightTime n f 0 α ∈ Ioc 0 (S.endA e) ∧ First (S.A e) 0 (flightTime n f 0 α) α := by
  have hz : ‖(0:W)‖ ≤ p.r/4 := by rw [norm_zero]; positivity
  have ht := (hp.passage_time hz hα).1
  rw [flightEnd,entryCoord,clip_zero,hg.inverse_zero hr,ha.2.1] at ht
  have hh : First (aMean ∘ launchPath n f 0) 0 (flightTime n f 0 α) α :=
    (hp _ hz _ hα).2.2.2.2.2.1
  refine ⟨ht,hh.congr_on ?_⟩
  intro s hs
  obtain ⟨hl,hv⟩ := ha.2.2 s (Icc_subset_Icc_right ht.2 hs)
  change _ = aMean (f.ψ (par s (f.lab (par 0 (f.inverse (clip n 0))) s)))
  rw [clip_zero,hg.inverse_zero hr,hl,hv,aMean,pt_fst,flat_apply,ite_eq_left rfl]

theorem StartChart.end_le (h : StartChart p n e (S.A e) k f)
    (ha : Anchored p S e f) (hm : Homogeneous p e D₁ (past p e) (S.endA e) (S.A e))
    (g : WaveLaunch p n l K b C M e (past p e) T δ A k)
    (hR : WaveReserve p l K b C M e (past p e) u T δ₀ A) :
    S.endA e ≤ u := by
  refine first_le_of_common hm.2.2.2.1 hR.exit ?_
  intro s hs hu
  have ht : s ∈ Icc (past p e) T := ⟨g.start.2.trans hs.1,by linarith [hR.later,hR.gap]⟩
  have hv := h.low_value g (hR.initial hm).symm
    (Icc_subset_Icc_right hm.2.2.2.2.2.1.le hs) (zero_mem_ballN n
      (by linarith [g.domain.radius] : 0 < 2*p.r)) (clip_zero _)
  rw [(ha.2.2 s hs).2,g.centered ht,scalarLift,meanPath,pt_add,add_zero] at hv
  simpa [aMean] using congrArg aMean hv

end FoldManifolds
