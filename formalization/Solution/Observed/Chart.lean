module
public import Solution.Damped.Family
public import Solution.Lower.Conclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytic chart data and comparison at transported points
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
variable {c₀ : ℕ → ℝ}
variable {q : PreparedModel p} {z₀ : Corridor q} {j₀ : PathBounds z₀} {B₀ R₀ : ℝ}

structure ObservedStart (p : Data) (n : ℕ) (e : ℝ) (φ : ℝ → ℝ) (k : Critical) (f : Frame) : Prop where
  seed : Starter p n e φ k f
  smooth : StartSmooth p n e f
  regular : ∀ x ∈ jetDomain p e, DifferentiableAt ℝ (lift n f.ψ) x
  value : ∀ {t : ℝ} {w : W}, t ∈ Icc 0 (horizon p e) → w ∈ ballN n (2*p.r) →
    low p e w = w → f.ψ (par t w) = lead p n e f w t
  compare : SampleComparison p e n f


theorem PricedCharts.observed (q : PricedCharts p l K b C M H a T c δ S) (hB : 1 ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n, ObservedStart p n e (S.A e) (S.crit n) (S.m e n) := by
  filter_upwards [q.relative hB,Ioc_mem_nhdsGT q.small.1] with e hr he n
  have q₀ := q.recovery he n
  exact ⟨q₀.seed,q₀.base.smooth,fun _ hx => (q₀.smooth_lift hx).differentiableAt one_ne_zero,
    fun {_ _} ht hw hl => q₀.at_low ht hw hl,hr n⟩

theorem FixedSelection.observed (h : FixedSelection q R₀ S) (hB : 1 ≤ p.B) (E : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n,
      ObservedStart {p with r := R₀} n e ((S.narrow E).A e) ((S.narrow E).crit n)
        ((S.narrow E).m e n) := by
  obtain ⟨_,_,_,_,_,_,_,hu,rfl⟩ := h.charts
  filter_upwards [hu.observed hB] with e hh n
  have hm := hh n
  exact ⟨hm.seed,hm.smooth,hm.regular,fun {_ _} => hm.value,hm.compare⟩

namespace ObservedStart
variable (h : ObservedStart p n e φ k f)
  (g : WaveLaunch p n l K b C M e (past p e) T δ A k)
  (hi : φ (past p e) = A (past p e))
include h g hi

theorem low_value (ht : t ∈ Icc 0 (horizon p e)) (hw : w ∈ ballN n (2*p.r))
    (hl : low p e w = w) :
    f.ψ (par t w) = bare p n e (past p e) (A (past p e)) k w t + meanPath p e t := by
  have hx : par t w ∈ jetDomain p e := jetDomain_mem g.order g.entry g.small.1 ⟨ht,hw.2⟩
  rw [h.value ht hw hl,lead,Pi.add_apply,started,activeLow_eq hw hl,
    h.seed.bare g.toForceJets g.small hw hl (show t ∈ stepInterval p e from wide_step hx.1),hi]

theorem finite_value (hn : 0 < n) (hn' : n ≤ J p e)
    (ht : t ∈ Icc 0 (horizon p e)) (hw : ‖w‖ < 2*p.r) :
    lift n f.ψ (par t w) = bare p n e (past p e) (A (past p e)) k w t +
      meanPath p e t + missingSlow n w := by
  have hw' : clip n w ∈ ballN n (2*p.r) := ⟨clip_idem _ _,(norm_clip_le _ _).trans_lt hw⟩
  have hl : low p e (clip n w) = clip n w := clip_nested hn hn' hw'.1
  change f.ψ (par t (clip n w)) + missingSlow n w = _
  rw [h.low_value g hi ht hw' hl,bare_clip]

theorem finite_plane (hn : 0 < n) (hn' : n ≤ J p e) (ht : t ∈ Ioo 0 (horizon p e))
    (hw : w ∈ ballN n (2*p.r)) :
    FreePlane p n e (past p e) (A (past p e)) k w t (fderiv ℝ (lift n f.ψ) (par t w)) := by
  have hx : par t w ∈ jetDomain p e := jetDomain_mem g.order g.entry g.small.1
    ⟨Ioo_subset_Icc_self ht,hw.2⟩
  refine free_plane g.toLaunchTime g.toForceJets g.data hw hn hx.1.1 (h.regular _ hx) ?_ ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact h.finite_value g hi hn hn' (Ioo_subset_Icc_self hs) hw.2
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw.2)] with v hv
  exact h.finite_value g hi hn hn' (Ioo_subset_Icc_self ht) hv

end ObservedStart


end FoldManifolds

