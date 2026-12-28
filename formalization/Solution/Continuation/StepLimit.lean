module
public import Solution.Continuation.MapLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence of the actual mixed increments for moving data
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t : ℝ} {A B : ι → Path}
  {Y Z : Path} {s : ι → ℝ}
variable {l n j : ℕ} {K b C M H N δ τ : ℝ} {r : ι → ℕ} {x y : E} {u : ι → E}
variable {U V G G' : ι → Path} {P F : Path} {a R ε : ℝ}
variable {d : ι → ℝ} {v w : StepPath p e} {W : ι → StepPath p e}

def weightedStep (p : Data) (e τ : ℝ) (j : ℕ) (Y : Path) :=
  conjugate p e (slowRate p e j) τ (pathOf p e Y)

theorem weightedStep_cancel (p : Data) (e τ : ℝ) (j : ℕ) (Y : Path) :
    conjugate p e (-slowRate p e j) τ (weightedStep p e τ j Y) = pathOf p e Y := by
  refine ContinuousMap.ext fun t => ?_
  rw [conjugate_inverse,weightedStep,conjugate_apply]
  exact inv_smul_smul₀ (tilt_pos p e τ j t.val).ne' _

theorem Mixed.weightedStep_fluc (h : Mixed p n e τ j a Z Y) (t : stepInterval p e) :
    FoldManifolds.fluc n (weightedStep p e τ j Y t) := by
  rw [weightedStep,conjugate_apply,pathOf_apply h.continuous]
  exact (h.fluc t.property).smul _

theorem Mixed.weightedStep_fixed (h : Mixed p n e τ j a Z Y)
    (hf : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hτ : τ ∈ stepInterval p e) (hc : ContinuousOn Z (stepInterval p e)) :
    mixMap (hτ.1.trans hτ.2) n τ j Z a (weightedStep p e τ j Y) = weightedStep p e τ j Y :=
  h.to_fixed hτ (pathOf_weighted h.continuous _ _)
    (hf.stepForcing_continuous he _ n τ j hc _)

theorem ForceJets.mixed_limit (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (g : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H N)
    (htest : ∀ n, keeps n j → DiagonalTest p n e j (N^6))
    (hr : Tendsto r φ atTop) (hs : Tendsto s φ (𝓝 τ)) (hd : Tendsto d φ (𝓝 a))
    (hτ : τ ∈ stepInterval p e) (ht : ∀ᶠ i in φ, s i ∈ stepInterval p e)
    (hA : ∀ᶠ i in φ, ContinuousOn (A i) (stepInterval p e))
    (hf : ∀ᶠ i in φ, ∀ t ∈ stepInterval p e, fluc (r i) (A i t))
    (hc : ContinuousOn Z (stepInterval p e)) (hz : PathLimit p e φ A Z)
    (hy : Mixed p pde e τ j a Z Y)
    (hB : ∀ᶠ i in φ, Mixed p (r i) e (s i) j (d i) (A i) (B i)) :
    PathLimit p e φ B Y := by
  let T := fun i => bandMap g.span (r i) (s i) j (A i) (d i)
  have hk := hr.eventually (eventually_gt_atTop j)
  have hb : ∀ᶠ i in φ, ResolventBound (T i) (bandLoss p j N) := by
    filter_upwards [hk,ht,hA,hf] with i hi hi' ha hb
    exact (htest _ (.inr hi)).resolve h he g (.inr hi) hi' ha hb _
  have hw : ∀ᶠ i in φ, T i (weightedStep p e (s i) j (B i)) =
      weightedStep p e (s i) j (B i) := by
    filter_upwards [hk,ht,hA,hB] with i hi hi' ha hb
    exact (h.bandMap_iff he hi' g.row (.inr hi) ha _ _).mpr (hb.weightedStep_fixed h he hi' ha)
  have hv := h.bandMap_limit he g hr hs hd hA hc hz hy.weightedStep_fluc
  rw [hy.weightedStep_fixed h he hτ hc] at hv
  apply pathLimit_of_pathOf (hB.mono fun _ h => h.continuous) hy.continuous
  simpa only [weightedStep_cancel] using
    conjugate_limit hs (ResolventBound.fixed_limit hb hw hv) (-slowRate p e j)

end FoldManifolds
