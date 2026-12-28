module
public import Solution.Starter.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A surrounding chart for a closed time strip with the prescribed columns
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {l u t : ℝ} {Z V : W → Path} {S : Set W} {w : W} {x : D}

def surfaceChart (l u : ℝ) (Z : W → Path) : Chart :=
  fun x => reflected l u (Z x.snd) x.fst

def surfaceLabel (l u : ℝ) (Z : W → Path) (x : ℝ × W) :=
  reflected l u (fun t => labelDiff Z t x.2) x.1

def surfaceVelocity (l u : ℝ) (V : W → Path) (w : W) (t : ℝ) :=
  V w (reflectedTime l u t)

namespace TimeSurface
variable (h : TimeSurface l u S Z V)
include h

theorem derivative (z : ℝ × W) (hz : z ∈ wider l u ×ˢ S) :
    HasFDerivAt (fun w => reflected l u (Z w) z.1) (surfaceLabel l u Z z) z.2 := by
  have hm := (h.label _ (mirroredTime_mem h.interval.le z.1) _ hz.2).hasFDerivAt
  have hr := (h.label _ (reflectedTime_mem h.interval.le hz.1) _ hz.2).hasFDerivAt
  exact (hm.add hm).sub hr

theorem label_continuous : ContinuousOn (surfaceLabel l u Z) (wider l u ×ˢ S) := by
  have hc {f : ℝ → ℝ} (hf : Continuous f) (hs : MapsTo f (wider l u) (Icc l u)) :
      ContinuousOn (fun z : ℝ × W => labelDiff Z (f z.1) z.2) (wider l u ×ˢ S) :=
    h.operators.comp (s := wider l u ×ˢ S) (f := fun z : ℝ × W => (f z.1,z.2)) ((hf.comp continuous_fst).prodMk
      continuous_snd).continuousOn (fun _ hz => ⟨hs hz.1,hz.2⟩)
  have hm := hc (mirroredTime_cont l u) fun _ _ => mirroredTime_mem h.interval.le _
  exact (hm.add hm).sub (hc (reflectedTime_cont l u) fun _ ht => reflectedTime_mem h.interval.le ht)

theorem extended (ht : x.fst ∈ wider l u) (hw : x.snd ∈ S) :
    ContDiffAt ℝ 1 (surfaceChart l u Z) x := by
  refine chart_smooth (Z := fun w => reflected l u (Z w)) (V := surfaceVelocity l u V)
    (isOpen_Ioo.prod h.labels) ⟨ht,hw⟩
    (fun _ hz => (h.curve _ hz.2).reflected_derivative h.interval hz.1)
    h.derivative ?_ h.label_continuous
  exact h.velocity.comp (s := wider l u ×ˢ S) (f := fun z : ℝ × W => (reflectedTime l u z.1,z.2))
    (((reflectedTime_cont l u).comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun _ hz => ⟨reflectedTime_mem h.interval.le hz.1,hz.2⟩)

theorem columns (ht : t ∈ Icc l u) (hw : w ∈ S) :
    fderiv ℝ (surfaceChart l u Z) (par t w) = chartCol (V w t) (labelDiff Z t w) := by
  have ha : (t,w) ∈ wider l u ×ˢ S := ⟨wider_mem h.interval ht,hw⟩
  have hb : wider l u ×ˢ S ∈ 𝓝 (t,w) := (isOpen_Ioo.prod h.labels).mem_nhds ha
  have hv := (h.curve w hw).reflected_derivative h.interval ha.1
  rw [reflectedTime_same ht] at hv
  have hi := joint_derivative (Z := fun v => reflected l u (Z v)) (x := par t w) hb hv
    (h.label_continuous.continuousAt hb) h.derivative
  have he : surfaceLabel l u Z (t,w) = labelDiff Z t w := reflected_same ht _
  exact hi.fderiv.trans (congrArg (chartCol (V w t)) he)

end TimeSurface


end FoldManifolds
