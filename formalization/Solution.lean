module
public import Interface
public import Solution.Threshold.Above
public import Solution.Threshold.Growth
public import Solution.Tangent.Iterations
public import Solution.Raw.Obstruction
public import Solution.Dynamics.Restore
public import Solution.Window.Rows
public import Solution.Threshold.Ages
public import Solution.Elliptic.Base
public import Solution.Starter.Windows
public import Solution.Comparison.Family
public import Solution.Window.Supply
public import Solution.Recovery.Local
public import Solution.Rank.Charts
public import Solution.Entry.Family
public import Solution.Exit.Family
public import Solution.Damping.Cross
public import Solution.Traverse.Local
public import Solution.Strip.Model
public import Solution.Shadow.Match
public import Solution.Attraction.Family
public import Solution.Alignment.Parameters
public import Solution.Point.Rank
public import Solution.Relaxation.Compare
public import Solution.Capture.Delay
public import Solution.Singular.Arcs
public import Solution.Inlet.Rates
public import Solution.Height.Witness
public import Solution.Initial.Family
public import Solution.Match.Physical
public import Solution.Raw.Conclusion
public import Solution.Germ.Uniform
public import Solution.Waves.Single
public import Solution.Waves.Sources
public import Solution.Waves.Inverse
public import Solution.Pairs.Identity
public import Solution.Pairs.Witness
public import Solution.RawWave.Conclusion
public import Solution.Lower.Perturb
public import Solution.Lower.Widths
public import Solution.Relative.Family
public import Solution.Lower.Conclusion
public import Solution.FixedPath.Times
public import Solution.Observed.Original
public import Solution.SlowTail.Discard
public import Solution.WeakInput.Family
public import Solution.HighColumns.Rank
public import Solution.LiftBounds.Score
public import Solution.HitSlip.Time
public import Solution.HitAge.Endpoint
public import Solution.Realized.Common
public import Solution.Rotation.Perturb
public import Solution.LeastGain.Small
public import Solution.PacketBand.Return
public import Solution.QuadPulse.Norms
public import Solution.OuterProbe.Project
public import Solution.CenterTilt.Width
public import Solution.CenterAge.Uniform
public import Solution.SmallGain.Choose
public import Solution.SwingCost.Turn
public import Solution.TurnWitness.Uniform
public import Solution.BandLimits.Boundary
public import Solution.FullThreshold.Common

/-!
# Galerkin limits of slow manifolds through a reaction–diffusion fold

Proofs for the frozen propositions, in Fourier coordinates.
Each imported module proves its estimates directly for the definitions in Statement.
-/

namespace FoldManifolds

public theorem theorem_A : TheoremA := by
  refine local_tracked fun {_} {_} {_} {_} {S} h ha => ?_
  filter_upwards [Ioc_mem_nhdsGT h.passage.selection.1.2.1.1] with E hE using
    (h.narrow hE).partA ha

public theorem theorem_B : TheoremB := by
  refine local_paired fun {_} q _ => ?_
  exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall
    fun _ {_} {_} {_} _ => Filter.Eventually.of_forall fun _ ha hb => ⟨ha,hb⟩

public theorem theorem_C : TheoremC := by
  refine local_tangent fun {_} _ _ => ?_
  exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall
    fun _ {_} {_} {_} _ => Filter.Eventually.of_forall fun _ h => h

public theorem theorem_8_3 : Theorem8_3 :=
  raw_from_turn fun _ => Filter.Eventually.of_forall fun _ {_} {_} {_} {_} h => h.obstructions

public theorem theorem_10_6 : Theorem10_6 := by
  intro h hh
  refine ⟨exists_algebraBound h hh,fun C hC ha => ?_⟩
  exact ⟨window_supply hh hC ha,individual_selection hh ha,
    fun _ _ _ _ _ _ _ hc => hc.full_selection hh hC ha⟩

end FoldManifolds
