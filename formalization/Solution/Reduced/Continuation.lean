module
public import Solution.Reduced.Feedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous extension of the slow feedback past the edge of the attracting branch
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


def ballClamp (R : ℝ) (x : X) := (R / max R ‖x‖) • x

theorem ballClamp_cont {R : ℝ} (hR : 0 < R) : Continuous (ballClamp R) :=
  (continuous_const.div (continuous_const.sup continuous_id'.norm)
    (fun _ => (hR.trans_le (le_max_left _ _)).ne')).smul continuous_id'

theorem ballClamp_norm {R : ℝ} (hR : 0 < R) (x : X) :
    ‖ballClamp R x‖ ≤ R ∧ ‖ballClamp R x‖ ≤ ‖x‖ := by
  have hp := hR.trans_le (le_max_left R ‖x‖)
  rw [ballClamp,norm_smul,Real.norm_of_nonneg (div_pos hR hp).le]
  exact ⟨(mul_le_mul_of_nonneg_left (le_max_right R ‖x‖) (div_pos hR hp).le).trans_eq
    (div_mul_cancel₀ _ hp.ne'),mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀
      (le_max_left _ _) hp.le)⟩

theorem ballClamp_of_mem {R : ℝ} (hR : 0 < R) {x : X} (hx : ‖x‖ ≤ R) :
    ballClamp R x = x := by rw [ballClamp,max_eq_left hx,div_self hR.ne',one_smul]

variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace BranchPlan
variable (h : BranchPlan d) {a b s t x x' : ℝ} {z z' : W} {n : ℕ} {v : X}

def raised (n : ℕ) (b : ℝ) (z : W) := vOf (max b (h.level n z)) z

theorem raised_mem (n : ℕ) (hb : |b| ≤ p.b) (hz : ‖z‖ < h.Z₀) :
    h.raised n b z ∈ h.strip n := by
  have hv := hb.trans_lt d.vertical
  have hl := h.level_size n hz
  have hi := (h.entrance n z hz).2
  simp only [strip,raised,gap,mem_ofPred_eq,vOf_zero_apply,tail_vOf]
  refine ⟨abs_lt.mpr ⟨(abs_lt.mp hv).1.trans_le (le_max_left _ _),
    max_lt (abs_lt.mp hv).2 (abs_lt.mp hl).2⟩,hz,sub_nonneg.mpr (le_max_right _ _),?_⟩
  exact sub_lt_iff_lt_add.mpr (max_lt (((abs_le.mp hb).2).trans_lt
    (sub_lt_iff_lt_add.mp hi)) (lt_add_of_pos_left _ h.hpos))

def meanTime (p : Data) (t : ℝ) := truncateAt p.b (p.b-t)
def flucInput (y : X) := tail (ballClamp (h.Z₀/2) y)

theorem flucInput_bound (y : X) : ‖h.flucInput y‖ < h.Z₀ ∧ ‖h.flucInput y‖ ≤ ‖y‖ := by
  obtain ⟨ha,hb⟩ := ballClamp_norm (half_pos h.room.1) y
  exact ⟨(norm_tail_le _).trans_lt (ha.trans_lt (half_lt_self h.room.1)),
    (norm_tail_le _).trans hb⟩

theorem meanTime_mem (p : Data) (hb : 0 < p.b) (t : ℝ) : |meanTime p t| ≤ p.b :=
  abs_le.mpr (truncateAt_mem hb _)

def argument (n : ℕ) (q : ℝ × X) : SpeedArg :=
  let b := meanTime p q.1
  let z := h.flucInput q.2
  (par (h.left n (h.raised n b z)) z,b)

theorem arg_mem (n : ℕ) (q : ℝ × X) : h.argument n q ∈ speedDomain d.A d.V d.Z := by
  have hb := meanTime_mem p d.tests.sections.1 q.1
  have hz := (h.flucInput_bound q.2).1
  exact ⟨((h.left_inside (h.raised_mem n hb hz)).trans_le h.withinA).le,
    hz.trans_le h.zslow,hb.trans d.vertical.le⟩

theorem arg_cont (n : ℕ) : Continuous (h.argument n) := by
  let z := fun q : ℝ × X => h.flucInput q.2
  let b := fun q : ℝ × X => meanTime p q.1
  have hz : Continuous z := tailCL.continuous.comp
    ((ballClamp_cont (half_pos h.room.1)).comp continuous_snd)
  have hb : Continuous b := (truncateAt_lipschitz p.b).continuous.comp
    (continuous_const.sub continuous_fst)
  have hl : Continuous (fun q => h.level n (z q)) :=
    continuous_iff_continuousAt.mpr fun q => (h.continuous_level n
      (h.flucInput_bound q.2).1).comp (f := z) hz.continuousAt
  have hr : Continuous (fun q => h.raised n (b q) (z q)) :=
    (flatLI.continuous.comp (hb.sup hl)).add (extLI.continuous.comp hz)
  have hi := (h.continuous_left n).comp_continuous hr
    (fun q => h.raised_mem n (meanTime_mem _ d.tests.sections.1 _) (h.flucInput_bound _).1)
  exact (pairCL.continuous.comp (hi.prodMk hz)).prodMk hb

def load (n : ℕ) := d.feedback n ∘ h.argument n

theorem load_control :
    ∃ M ≥ 0, ∀ n, BoundedLoad (h.load n) (M*h.Z₀) (2*p.b) ∧
      ∀ t y, ‖h.load n (t,y)‖ ≤ M*‖y‖ := by
  obtain ⟨M,hM,he⟩ := d.feedback_linear
  have hb (n q) : ‖h.load n q‖ ≤ M*‖h.flucInput q.2‖ := he n _ (h.arg_mem n q)
  exact ⟨M,hM,fun n => ⟨⟨(d.feedback_cont n).comp_continuous (h.arg_cont n) (h.arg_mem n),
    fun t _ y => (hb n (t,y)).trans (mul_le_mul_of_nonneg_left (h.flucInput_bound y).1.le hM),
    fun _ _ _ => d.feedback_zero _ _⟩,fun t y =>
      (hb n (t,y)).trans (mul_le_mul_of_nonneg_left (h.flucInput_bound y).2 hM)⟩⟩

end BranchPlan

end FoldManifolds
