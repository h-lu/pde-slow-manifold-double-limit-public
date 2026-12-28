module
public import Solution.Continuation.StepLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The full one-step test from its two finite-rank hypotheses
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}
variable {U₀ : ℝ}
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g₀ : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
  (hr : DiagonalTest p n e j (D₀^6)) (hn : keeps n j)

theorem selectedSlow_continuous (j : ℕ) : Continuous (selectedSlow j) :=
  pt_continuous continuous_const ((slowRow j).continuous.smul continuous_const)

theorem PathLimit.restrictPair (hc : ContinuousOn Z (stepInterval p e)) :
    PathLimit p e atTop (fun n => FoldManifolds.restrictPair n ∘ Z) Z :=
  fun _ ht => rank_restrict tendsto_fst ((hc _ ht).tendsto.comp tendsto_snd)

variable {V₀ : ℝ}

include h he g₀

theorem ForceJets.mixed_estimate_pde
    (htest : ∀ n, keeps n j → DiagonalTest p n e j (D₀^6))
    (hstep : ∀ n, 0 < n → StepCost p n e V₀ U₀)
    (hj : J p e ≤ j) (hτ : τ ∈ Icc 0 (horizon p e))
    (hc : ContinuousOn Z (stepInterval p e)) (hz : ∀ t ∈ stepInterval p e, fluc pde (Z t))
    (hy : Mixed p pde e τ j a Z Y) (ht : t ∈ stepInterval p e) :
    let y := tilt p e τ j t • Y t
    ‖y‖ ≤ U₀*|a| ∧ ∀ i ∈ Icc (-p.h) p.h, let d := (q p j)^((i-p.h)/2)*|a|
      ‖obs p i y‖ ≤ V₀*d ∧
      ‖obs p i (y - selectedSlow j y)‖ ≤ V₀ * rowDecay p j * d := by
  let A := fun n => restrictPair n ∘ Z
  let B := fun n => Classical.epsilon (Mixed p n e τ j a (A n))
  have hA (n) : ContinuousOn (A n) (stepInterval p e) :=
    (restrictPair n).continuous.comp_continuousOn hc
  have hf (n) (s) (hs : s ∈ stepInterval p e) : fluc n (A n s) := (hz _ hs).restrict n
  have ht' := g₀.observe hτ
  have hB : ∀ᶠ n in atTop, Mixed p n e τ j a (A n) (B n) := by
    filter_upwards [eventually_gt_atTop j] with n hn
    obtain ⟨v,hv,_⟩ := (htest n (.inr hn)).solve h he g₀ (.inr hn) ht' (hA n) (hf n) a
    exact Classical.epsilon_spec ⟨v,hv⟩
  have h₁ := h.mixed_limit he g₀ htest tendsto_id tendsto_const_nhds tendsto_const_nhds
    ht' (Eventually.of_forall fun _ => ht') (Eventually.of_forall hA) (Eventually.of_forall hf)
    hc (PathLimit.restrictPair hc) hy hB
  have hlim := (h₁.fixed ht).const_smul (tilt p e τ j t)
  have hb := ((eventually_gt_atTop j).and hB).mono fun n hn =>
    hstep n (g₀.row.trans hn.1) τ hτ j ⟨hj,hn.1⟩ _ (hA n) (hf n) a _ hn.2 t ht
  refine ⟨le_of_tendsto hlim.norm (hb.mono fun _ h => h.1),fun i hi => ?_⟩
  have hu := ((selectedSlow_continuous j).tendsto _).comp hlim
  exact ⟨le_of_tendsto (((obs_continuous hi.2).tendsto _).comp hlim).norm
    (hb.mono fun _ h => (h.2 _ hi).1),
    le_of_tendsto (((obs_continuous hi.2).tendsto _).comp (hlim.sub hu)).norm
      (hb.mono fun _ h => (h.2 _ hi).2)⟩

omit g₀ in
theorem ForceJets.one_step_of_costs
    (hg : ∀ j ≥ J p e, BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
    (htest : ∀ j ≥ J p e, ∀ n, keeps n j → DiagonalTest p n e j (D₀^6))
    (hstep : ∀ n, 0 < n → StepCost p n e V₀ U₀) (n : ℕ) : OneStep p n e V₀ U₀ := by
  intro τ hτ j hj hn Z hc hz a
  have g := hg j hj
  obtain ⟨Y,hY,hu⟩ := (htest j hj n hn).solve h he g hn (g.observe hτ) hc hz a
  refine ⟨Y,hY,hu,fun t ht => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · exact h.mixed_estimate_pde he g (htest j hj) hstep hj hτ hc hz hY ht
  · exact hstep n hp τ hτ j ⟨hj,hn.resolve_left hp.ne'⟩ Z hc hz a Y hY t ht

end FoldManifolds
