module
public import Solution.Entry.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing graph estimates to the whole image and the projected derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e K b C M R L t r δ d : ℝ} {k : Critical} {f : Frame}
  {S : Family} {g : W → W} {y z v w : W} {x : D} {a T c C₀ : ℝ}

namespace EntranceBounds

variable (h : EntranceBounds p n k f L) (hg : EntranceData p n k)
  (hs : RootStability p δ R) (hi : LabelInverse p.r (slowChange n f) f.inverse)
include h hi

theorem physical (hz : z ∈ entrySet p n f) : Hgraph f z = fullGraph n f z := by
  simp only [Hgraph,fullGraph,fullFast,Function.comp_apply,(h.output hi hz).1.1]

theorem graph_near (hz : z ∈ entrySet p n f) :
    Hgraph f ∘ clip n =ᶠ[𝓝 z] fullGraph n f ∘ clip n := by
  have hu : z ∈ clip n ⁻¹' entrySet p n f := by rw [mem_preimage,h.image_active hz]; exact hz
  filter_upwards [(h.open_image hi).mem_nhds hu] with v hv
  exact h.physical hi hv

include hg

theorem smooth_full_graph (hz : z ∈ entrySet p n f) : ContDiffAt ℝ 1 (fullGraph n f) z :=
  (h.full_smooth hg (h.output hi hz).1.2).comp z (hi.smooth _ ((h.image _).mp hz).1)

theorem smooth_graph (hz : z ∈ entrySet p n f) : ContDiffAt ℝ 1 (Hgraph f ∘ clip n) z := by
  have hu : clip n z ∈ entrySet p n f := by rwa [h.image_active hz]
  exact ((h.smooth_full_graph hg hi hu).comp z (f := clip n) (clipCL n).contDiff.contDiffAt).congr_of_eventuallyEq
    (h.graph_near hi hz)

include hs

theorem lip_graph (hz : z ∈ entrySet p n f) (hy : y ∈ entrySet p n f) :
    ‖Hgraph f z-Hgraph f y‖ ≤ (1+rootLip p)*(4/3)*‖z-y‖ := by
  rw [h.physical hi hz,h.physical hi hy,mul_assoc]
  exact (h.full_lip hg hs (h.output hi hz).1.2 (h.output hi hy).1.2).trans
    (mul_le_mul_of_nonneg_left (hi.lip _ ((h.image _).mp hz).1 _ ((h.image _).mp hy).1)
      (by linarith [hs.lip]))

theorem jet_graph (hz : z ∈ ballN n (p.r/2)) :
    jet n (Hgraph f - baseField p k) z ≤ graphFactor p R * L := by
  have hu := h.covers hi hz
  have hv := ((h.image _).mp hu).1
  have hz' : ‖z‖ < p.r := by linarith [hz.2,h.radius]
  let F := fullGraph n f - baseLift p n k
  have he : (Hgraph f - baseField p k) ∘ clip n =ᶠ[𝓝 z] F ∘ clip n := by
    filter_upwards [h.graph_near hi hu] with v ha
    simp only [Function.comp_apply] at ha
    simp only [F,Function.comp_apply,Pi.sub_apply,baseLift,clip_idem,ha]
  have hd := ((h.smooth_full_graph hg hi hu).differentiableAt one_ne_zero).hasFDerivAt.sub
    ((baseLift_smooth hg (show ‖z‖ < 2*p.r by linarith [h.radius])).differentiableAt
      one_ne_zero).hasFDerivAt
  have hf : HasFDerivAt F (fderiv ℝ (fullGraph n f) z - fderiv ℝ (baseLift p n k) z)
      (clip n z) := by rw [hz.1]; exact hd
  rw [jet,Pi.sub_apply,h.physical hi hu,← baseLift_apply hz,
    he.fderiv_eq,(hf.comp z (clipCL n).hasFDerivAt).fderiv,graphFactor,add_mul]
  exact add_le_add (h.graph_value hg hs hi hv hz')
    ((norm_preclip_le _ _).trans (h.graph_deriv hg hs hi hv hz'))

end EntranceBounds


end FoldManifolds

