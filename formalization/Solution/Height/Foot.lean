module
public import Solution.Height.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Every singular slow component comes from an elliptic point
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

structure EllipticFoot (q : PreparedModel p) (w v : E) : Prop where
  elliptic : Elliptic p pde v.fst v.snd
  region : v ∈ fieldRegion q.K q.b 0
  attached : w.snd = v.snd
  initial : p.b/2 ≤ bMean w → w = v
  mean : |aMean v| < q.block.A
  slow : |bMean v| ≤ p.b
  slope : |fu p.R (aMean v,bMean v,0)| + partialCost p q.l q.b q.C * waveSize v ≤ μ p 1/2

theorem RegularBranch.foot (m : RegularBranch q pde a R w₀ T Z)
    (hR : partialCost p q.l q.b q.C*(q.block.C+1)*R < q.block.L)
    (hs : s ∈ Icc 0 T) (hv : w.snd = (Z s).snd) (hh : p.b/2 ≤ bMean w → w = Z s) :
    EllipticFoot q w (Z s) := by
  have h := m.toReducedProfile
  refine ⟨h.elliptic hs,m.region _ hs,hv,hh,h.inside hs,h.center hs,?_⟩
  have ha := ((h.inside hs).trans q.block.aroom).trans q.block.hA
  have hf := q.block.tests.slope ha.le ((h.center hs).trans q.block.tests.vertical.le)
  have hw := mul_le_mul_of_nonneg_left ((h.wave hs).trans
    (mul_le_mul_of_nonneg_left (m.label _ hs).le (add_nonneg q.graph_nn one_pos.le)))
      (partialCost_nn p q.l q.b q.C)
  linarith only [hf,hw,hR,q.block.tests.gap,q.block.tests.rate]

theorem PreparedModel.feet (q : PreparedModel p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ B, ∀ w ∈ singularSet (chosen p B r) pde (q.κ pde),
      ∃ v, EllipticFoot q w v := by
  obtain ⟨R,hR,hR',ht⟩ := ((show ∀ᶠ R in 𝓝[>] (0:ℝ), R ∈ Ioc 0 q.branch.Z₀ from
    Ioc_mem_nhdsGT q.branch.room.1).and ((tiny_mul (3*q.branch.C) (half_pos one_pos)).and
      (tiny_mul (partialCost p q.l q.b q.C*(q.block.C+1)) q.block.tests.rate))).exists
  have hb := q.domain.entry
  filter_upwards [q.regular_branches (show 0 < p.b/64 by positivity)
    (by linarith) hR hR'.le] with r hr B w hw
  obtain ⟨x,hx,u,rfl⟩ := mem_iUnion₂.mp hw
  have m := hr pde x hx
  have h := m.toReducedProfile
  change ∃ v, EllipticFoot q (singularArc p (q.κ pde) x u) v
  rcases le_total u.val (1/2) with hu|hu
  · rw [h.in_arc hu]
    exact ⟨_,m.foot ht ⟨mul_nonneg (by linarith [u.property.1]) h.positive.le,
      mul_le_of_le_one_left h.positive.le (by linarith)⟩ rfl (fun _ => rfl)⟩
  · rw [h.out_arc hu]
    have hi := right_mem_Icc.mpr h.positive.le
    refine ⟨_,m.foot ht hi rfl (fun h' => ?_)⟩
    change p.b/2 ≤ bMean (incoming (q.κ pde) x ((q.κ pde).T x)) at h'
    rw [h.clock _ hi] at h'
    linarith only [h',h.times.1]

theorem observed_slow (hs : s ≤ p.h) (w w' : E) :
    |bMean w-bMean w'| ≤ ‖obs p s (w-w')‖ := by
  refine le_trans ?_ (observed_components _ _ _ _).2
  simpa [bMean,lower_coord p hs] using coord_le (lower p s (w.snd-w'.snd)) 0

end FoldManifolds

