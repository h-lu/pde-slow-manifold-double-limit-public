module
public import Solution.Continuation.Resolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed paths and smooth dependence at the fixed rank exponent
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

section Solve
variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}
variable {U₀ : ℝ}
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g₀ : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
  (hr : DiagonalTest p n e j (D₀^6)) (hn : keeps n j)

include h he g₀ hr hn in
theorem DiagonalTest.solve (hτ : τ ∈ stepInterval p e) (hc : ContinuousOn Z (stepInterval p e))
    (hz : ∀ t ∈ stepInterval p e, fluc n (Z t)) (a : ℝ) :
    ∃ Y, Mixed p n e τ j a Z Y ∧
      ∀ Y', Mixed p n e τ j a Z Y' → EqOn Y' Y (stepInterval p e) := by
  obtain ⟨y,hy,hu⟩ := (hr.resolve h he g₀ hn hτ hc hz a).exists_fixed
  have heq := h.bandMap_iff he hτ g₀.row hn hc a
  obtain ⟨Y,hw,hY⟩ := h.mixed_of_fixed he hτ g₀.row hn hc ((heq y).mp hy)
  refine ⟨Y,hY,fun Z' hZ' => ?_⟩
  obtain ⟨w,hw'⟩ := hZ'.weighted
  have h₀ := hu w ((heq w).mpr (hZ'.to_fixed hτ hw'
    (h.stepForcing_continuous he g₀.span n τ j hc _)))
  exact (h₀ ▸ hw' : WeightedPath p e τ j Z' y).eq hw

end Solve
section Smooth
variable {p : Data} {n j l : ℕ} {e K b C M H D τ t a : ℝ}
  {Z Y F G : Path} {v w : StepPath p e}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {x : V}
  {T X₀ : V → ℝ} {B W₀ : V → Path}

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D)
  (ht : ContDiffAt ℝ 1 T x) (hx : ContDiffAt ℝ 1 X₀ x)
  (hb : ContDiffAt ℝ 1 (fun z => pathOf p e (B z)) x)
  (hz : ∀ᶠ z in 𝓝 x, ContinuousOn (B z) (stepInterval p e))
include h he g ht hx hb hz

omit [CompleteSpace V] in
theorem mix_band_smooth (n : ℕ) (v : StepPath p e) :
    ContDiffAt ℝ 1 (Function.uncurry (fun z => mixMap g.span n (T z) j (B z) (X₀ z))) (x,v) := by
  let Y := fun z : V × StepPath p e => incrementRhs p n e (T z.1) j (pathOf p e (B z.1)) z.2
  let Q := fun z : V × StepPath p e => T z.1
  let G := fun z : V × StepPath p e => pathOf p e (B z.1)
  let R := fun z : V × StepPath p e => X₀ z.1
  have hq : ContDiffAt ℝ 1 Q (x,v) := ht.comp (x,v) contDiffAt_fst
  have hr : ContDiffAt ℝ 1 R (x,v) := hx.comp (x,v) contDiffAt_fst
  have hg : ContDiffAt ℝ 1 G (x,v) := hb.comp (x,v) contDiffAt_fst
  have hy : ContDiffAt ℝ 1 Y (x,v) :=
    h.incrementRhs_smooth (T := Q) (B := G) (W₀ := Prod.snd)
      he (by linarith [g.parameter.2]) hq hg contDiffAt_snd n j
  let A := fun z : V × StepPath p e => readIntegral g.span j (Q z) (Y z)
  have ha : ContDiffAt ℝ 1 A (x,v) :=
    (readIntegral_smooth g.span j).contDiffAt.comp (x,v) (hq.prodMk hy)
  let r := fun z : V × StepPath p e => greenCL g.span j g.zero (R z - A z,Y z)
  have h₀ : ContDiffAt ℝ 1 r (x,v) :=
    (greenCL g.span j g.zero).contDiff.contDiffAt.comp (x,v) ((hr.sub ha).prodMk hy)
  refine h₀.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto (x,v)).eventually hz] with z hs
  exact h.mixMap_formula he g.span g.zero hs n (T z.1) j (X₀ z.1) z.2

end ForceJets

variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D)
  (ht : ContDiffAt ℝ 1 T x) (hx : ContDiffAt ℝ 1 X₀ x)
  (hb : ContDiffAt ℝ 1 (fun z => pathOf p e (B z)) x)
  (hz : ∀ᶠ z in 𝓝 x, ContinuousOn (B z) (stepInterval p e))
  (hu : ∀ᶠ z in 𝓝 x, T z ∈ stepInterval p e)
  (hm : ∀ᶠ z in 𝓝 x, Mixed p n e (T z) j (X₀ z) (B z) (W₀ z))
  (hf₁ : ∀ᶠ z in 𝓝 x, ∀ t ∈ stepInterval p e, fluc n (B z t))
  (htest : DiagonalTest p n e j (D^6))
  (hkept : keeps n j)
include h he g ht hx hb hz hu hm hf₁ htest hkept

theorem ForceJets.band_increment_smooth :
    ContDiffAt ℝ 1 (fun z => pathOf p e (W₀ z)) x := by
  let L := fun z => conjugate p e (slowRate p e j) (T z) (pathOf p e (W₀ z))
  let A := fun z => bandMap g.span n (T z) j (B z) (X₀ z)
  have hf : ContDiffAt ℝ 1 (Function.uncurry A) (x,L x) :=
    (h.mix_band_smooth he g ht hx hb hz n (projectedPath p e n (L x))).comp (x,L x)
      (f := fun z => (z.1, projectedPath p e n z.2))
      (contDiffAt_fst.prodMk ((projectedPath p e n).contDiff.contDiffAt.comp _ contDiffAt_snd))
  have hv : ∀ᶠ z in 𝓝 x, A z (L z) = L z := by
    filter_upwards [hu,hm,hz] with z h₁ h₂ h₃
    apply (h.bandMap_iff he h₁ g.row hkept h₃ (X₀ z) (L z)).mpr
    exact h₂.to_fixed h₁ (pathOf_weighted h₂.continuous _ _)
      (h.stepForcing_continuous he g.span n _ _ h₃ _)
  have hh : ContDiffAt ℝ 1 L x := resolvent_contDiffAt hf hv (U := bandLoss p j D) (by
    filter_upwards [hu,hz,hf₁] with z h₁ h₂ h₃ using htest.resolve h he g hkept h₁ h₂ h₃ _)
  apply (conjugate_smooth ht hh (-slowRate p e j)).congr_of_eventuallyEq
  filter_upwards with z
  refine ContinuousMap.ext fun t => ?_
  unfold L
  rw [conjugate_inverse,conjugate_apply]
  exact (inv_smul_smul₀ (tilt_pos p e (T z) j t.val).ne' _).symm

end Smooth

end FoldManifolds
