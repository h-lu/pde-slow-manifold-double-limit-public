module
public import Solution.Frozen.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The common parameter domain and its homogeneous section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K A V Y Z L M A' V' a v : ℝ} {b θ : ℝ → ℝ} {R : Reaction}
  {x : D} {w : Phase} {y : Phase × D} {n k : ℕ}

def slowPatch (V Z : ℝ) : Set D := {x | |x.snd 0| < V ∧ ‖Q x.snd‖ < Z}

def fullSlab (Y V Z : ℝ) := fluctuationSlab Y ×ˢ slowPatch V Z

theorem slowPatch_eq (V Z : ℝ) : slowPatch V Z =
    (coeffCL 0 ∘L labelCL) ⁻¹' ball 0 V ∩ (removeCL ∘L labelCL) ⁻¹' ball 0 Z := by
  ext x; simp [slowPatch,mem_ball,dist_eq_norm,labelCL]

theorem slowPatch_open (V Z : ℝ) : IsOpen (slowPatch V Z) := by
  rw [slowPatch_eq]
  exact (isOpen_ball.preimage (coeffCL 0 ∘L labelCL).continuous).inter
    (isOpen_ball.preimage (removeCL ∘L labelCL).continuous)

theorem slowPatch_convex (V Z : ℝ) : Convex ℝ (slowPatch V Z) := by
  rw [slowPatch_eq]
  exact ((convex_ball _ _).linear_preimage (coeffCL 0 ∘L labelCL).toLinearMap).inter
    ((convex_ball _ _).linear_preimage (removeCL ∘L labelCL).toLinearMap)

theorem fullSlab_convex (Y V Z : ℝ) : Convex ℝ (fullSlab Y V Z) :=
  (convex_fluctuationSlab _).prod (slowPatch_convex _ _)

theorem slowPatch_label (a : ℝ) {z : W} (hv : |v| < V) (hz : ‖z‖ < Z) :
    par a (vOf v z) ∈ slowPatch V Z := by
  simpa only [slowPatch,mem_ofPred_eq,par_snd,vOf_zero_apply,Q_vOf,norm_ext] using And.intro hv hz

theorem slowPatch_flat (a : ℝ) (hv : |v| < V) (hz : 0 < Z) :
    par a (flat v) ∈ slowPatch V Z := by
  simpa [slowPatch,Q] using And.intro hv hz

theorem slowPatch_size (hx : x ∈ slowPatch V Z) : ‖x.snd‖ ≤ V+Z := by
  have hi := norm_le_norm_sub_add x.snd (P 1 x.snd)
  rw [show x.snd-P 1 x.snd = Q x.snd from rfl,P_one,norm_flat] at hi
  exact hi.trans (by rw [add_comm]; exact add_le_add hx.1.le hx.2.le)

theorem slowPatch_rest (hx : x ∈ slowPatch V Z) :
    par x.fst (flat (x.snd 0)) ∈ slowPatch V Z :=
  slowPatch_flat _ hx.1 ((norm_nonneg _).trans_lt hx.2)

theorem dist_rest (x : D) : ‖x - par x.fst (flat (x.snd 0))‖ = ‖Q x.snd‖ := by
  rw [show x - par x.fst (flat (x.snd 0)) = par 0 (Q x.snd) by
    apply par_ext <;> simp [Q,P_one],par_norm]

theorem dist_flat_phase (w : Phase) : ‖w-(w.1,(0:X))‖ = ‖w.2‖ := by
  simp [Prod.norm_def]

def restPoint (y : Phase × D) : Phase × D :=
  ((y.1.1,0),par y.2.fst (flat (y.2.snd 0)))

theorem rest_mem (hy : y ∈ fullSlab Y V Z) : restPoint y ∈ fullSlab Y V Z := by
  refine ⟨?_,slowPatch_rest hy.2⟩
  change ‖(0:X)‖ ≤ Y; rw [norm_zero]
  exact (norm_nonneg _).trans hy.1

theorem rest_dist (hy : y ∈ fullSlab Y V Z) : ‖y-restPoint y‖ ≤ max Y Z := by
  change ‖(y.1-(y.1.1,(0:X)),y.2-par y.2.fst (flat (y.2.snd 0)))‖ ≤ _
  rw [Prod.norm_def,dist_flat_phase,dist_rest]
  exact max_le_max hy.1 hy.2.2.le

theorem fullSlab_mono (hy : Y ≤ A) (hz : Z ≤ V') :
    fullSlab Y V Z ⊆ fullSlab A V V' :=
  fun _ h => ⟨le_trans h.1 hy,h.2.1,h.2.2.trans_le hz⟩

end FoldManifolds
