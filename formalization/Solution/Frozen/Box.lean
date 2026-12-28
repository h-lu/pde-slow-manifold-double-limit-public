module
public import Solution.Frozen.Global
public import Solution.Passage.Prepared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict scalar margins and global extensions at zero parameter
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K A V L A' V' a v : ℝ} {b : ℝ → ℝ} {R : Reaction}

structure SectionBox (p : Data) (A V L : ℝ) (b : ℝ → ℝ) : Prop where
  sections : Sections p
  upper : max |ub p| p.ρ < A
  vertical : p.b < V
  rate : 0 < L
  gap : 5*L < μ p 1
  box : ∀ a ∈ Icc (-A) A, |b a| < V ∧ ContDiffAt ℝ 2 b a ∧ 0 < iteratedDeriv 2 b a ∧
    ∀ v ∈ Icc (-V) V, ContDiffAt ℝ ∞ p.R.f (a,v,0) ∧ ContDiffAt ℝ ∞ p.R.g (a,v,0) ∧
      |deriv (fun u => p.R.f (u,v,0)) a| < L ∧ (p.R.f (a,v,0) = 0 ↔ v = b a) ∧
      (v = b a ∨ (0 ≤ a ∧ v = 0) → deriv (fun z => p.R.f (a,z,0)) v < 0)

theorem Sections.sectionBox (hs : Sections p) : ∃ A V L b, SectionBox p A V L b := by
  obtain ⟨A,hA,V,hV,L,hr,hL,b,h⟩ := hs.2.2.2.2.2.2.2
  exact ⟨A,V,L,b,hs,hA,hV,hr,hL,h⟩

structure ZeroExtension (p : Data) (A V : ℝ) (R : Reaction) : Prop where
  fast : ContDiff ℝ ∞ R.f
  slow : ContDiff ℝ ∞ R.g
  values : ∀ a, |a| ≤ A → ∀ v, |v| ≤ V → R.f (a,v,0) = p.R.f (a,v,0) ∧
    R.g (a,v,0) = p.R.g (a,v,0)

namespace SectionBox
variable (h : SectionBox p A V L b)
include h

theorem apos : 0 < A := h.sections.2.1.trans_le (le_max_right _ _) |>.trans h.upper

theorem vpos : 0 < V := h.sections.1.trans h.vertical

theorem original {x : ℝ} (hx : |x| ≤ A) {z : ℝ} (hz : |z| ≤ V) :
    ContDiffAt ℝ ∞ p.R.f (x,z,0) ∧ ContDiffAt ℝ ∞ p.R.g (x,z,0) :=
  let hh := (h.box x (abs_le.mp hx)).2.2.2 z (abs_le.mp hz)
  ⟨hh.1,hh.2.1⟩

theorem extend (ha : 0 < A') (ha' : A' < A) (hv : 0 < V') (hv' : V' < V) :
    ∃ R, ZeroExtension p A' V' R := by
  obtain ⟨f,hf⟩ := exists_saturation ha ha'
  obtain ⟨g,hg⟩ := exists_saturation hv hv'
  let H : BoxPoint → BoxPoint := fun x => (f x.1,g x.2.1,0)
  have hh : ContDiff ℝ ∞ H :=
    (hf.smooth.comp contDiff_fst).prodMk
      ((hg.smooth.comp (contDiff_fst.comp contDiff_snd)).prodMk contDiff_const)
  have hs (x : BoxPoint) := h.original (hf.size x.1) (hg.size x.2.1)
  refine ⟨⟨p.R.f ∘ H,p.R.g ∘ H⟩,contDiff_iff_contDiffAt.mpr
    (fun x => (hs x).1.comp x (f := H) hh.contDiffAt),contDiff_iff_contDiffAt.mpr
      (fun x => (hs x).2.comp x (f := H) hh.contDiffAt),fun x hx z hz => ?_⟩
  simp only [Function.comp_apply,H,hf.fix _ hx,hg.fix _ hz,and_self]

theorem partials (he : ZeroExtension p A' V' R) (ha : |a| < A') (hv : |v| < V')
    (ha' : A' ≤ A) (hv' : V' ≤ V) :
    partialScalar R.f eU (a,v,0) = fu p.R (a,v,0) ∧
    partialScalar R.f eV (a,v,0) = fv p.R (a,v,0) := by
  have hf := (h.original (ha.le.trans ha') (hv.le.trans hv')).1
  refine ⟨(hasDerivAt_fast_u he.fast.contDiffAt).unique
    ((hasDerivAt_fast_u hf).congr_of_eventuallyEq ?_),
    (hasDerivAt_fast_v he.fast.contDiffAt).unique
      ((hasDerivAt_fast_v hf).congr_of_eventuallyEq ?_)⟩
  · filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ha)] with x hx
    exact (he.values x hx.le v hv.le).1
  · filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hv)] with y hy
    exact (he.values a ha.le y hy.le).1

theorem slope (ha : |a| ≤ A) (hv : |v| ≤ V) : |fu p.R (a,v,0)| < L := by
  have hh := (h.box a (abs_le.mp ha)).2.2.2 _ (abs_le.mp hv)
  rw [← (hasDerivAt_fast_u hh.1).deriv]; exact hh.2.2.1

theorem margins {d : Bounds} {Y : ℝ} (ha : d.A + K*Y < A) (hv : d.V + K*d.Z < V) :
    FieldMargins p K Y d := ⟨A,ha,V,hv,L,h.rate,h.gap,b,h.box⟩

end SectionBox

end FoldManifolds
