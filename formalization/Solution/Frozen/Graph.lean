module
public import Solution.Frozen.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The joint C³ graph with zero mean, retained modes and strict fluctuation bound
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ}
namespace FrozenPlan

variable (d : FrozenPlan p K) {n : ℕ} {x : D} {a v : ℝ} {z : W}

def G (n : ℕ) := pastField p d.Y (μ p 1/5) (frozenForce p d.R d.θ n)
def C := pastGraphBound d.Y (μ p 1/5) d.r d.M
def phase (n : ℕ) (v : X) (w : Phase) :=
  frozenForce p d.R d.θ n (w,par 0 v)

theorem graph_formula (n : ℕ) (a : ℝ) (v : X) :
    d.G n (par a v) = pastGraph p d.Y (μ p 1/5) (d.phase n v) a := rfl

theorem apos : 0 < d.A := (d.tests.sections.2.1.trans_le (le_max_right _ _)).trans d.upper
theorem vpos : 0 < d.V := d.tests.sections.1.trans d.vertical
include d in
theorem kpos : 0 < K := zero_lt_one.trans_le d.alg.1
theorem aroom : d.A < d.A₁ := (lt_add_of_pos_right _ (mul_pos d.kpos d.ypos)).trans d.fast
theorem vroom : d.V < d.V₁ := (lt_add_of_pos_right _ (mul_pos d.kpos d.zpos)).trans d.slow

theorem graph_jets (n : ℕ) : JetBounds (slowPatch d.V₁ d.Z) 3 d.C (d.G n) :=
  ((d.history n).graph_jet d.ypos.le).jetBounds (slowPatch_open _ _) (slowPatch_convex _ _)

theorem graph_smooth (n : ℕ) (hx : x ∈ slowPatch d.V₁ d.Z) : Smooth3 d.C (d.G n) x :=
  (d.history n).graph_smooth d.ypos.le hx

theorem graph_flat (n : ℕ) (a : ℝ) (hv : |v| < d.V₁) :
    d.G n (par a (flat v)) = 0 := by
  have hf := (d.history n).force _ (slowPatch_flat a hv d.zpos)
  exact hf.constant_graph (fun t => by rw [frozenForce_flat d.order d.length]) a

theorem graph_bound (n : ℕ) (hx : x ∈ slowPatch d.V₁ d.Z) :
    ‖d.G n x‖ ≤ d.C*‖Q x.snd‖ := by
  have hh := (d.graph_jets n).diff (slowPatch_convex _ _) (slowPatch_rest hx) hx
  rwa [d.graph_flat n _ hx.1,sub_zero,dist_rest] at hh

theorem graph_strict (n : ℕ) (hx : x ∈ slowPatch d.V₁ d.Z) : ‖d.G n x‖ < d.Y :=
  (d.graph_bound _ hx).trans_lt
    ((mul_le_mul_of_nonneg_left hx.2.le (d.graph_jets n).nn).trans_lt d.strict)

theorem graph_mean (n : ℕ) (hx : x ∈ slowPatch d.V₁ d.Z) : d.G n x 0 = 0 :=
  ((d.history n).force x hx).graph_mean _

theorem graph_retained (n : ℕ) (hx : x ∈ slowPatch d.V₁ d.Z) :
    P n (d.G n x) = d.G n x :=
  ((d.history n).force x hx).retained (fun _ _ => P_idem _ _) _

theorem graph_fluc (n : ℕ) (hx : x ∈ slowPatch d.V₁ d.Z) : Q (d.G n x) = d.G n x := by
  rw [Q,P_one,d.graph_mean _ hx,flat_zero,sub_zero]

theorem physical (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ ≤ d.Z)
    {w : X} (hw : ‖w‖ ≤ d.Y) :
    PhysicalBox p d.A₁ d.V₁ (pt (flat a+w) (vOf v z)) := by
  exact physical_flat d.order d.length d.alg
    ((add_le_add ha (mul_le_mul_of_nonneg_left hw d.kpos.le)).trans d.fast.le)
    ((add_le_add hv (mul_le_mul_of_nonneg_left ((norm_ext z).le.trans hz) d.kpos.le)).trans
      d.slow.le)

theorem graph_regular (n : ℕ) (ha : |a| ≤ d.A) (hv : |v| ≤ d.V) (hz : ‖z‖ < d.Z) :
    Regular p 0 (pt (flat a+d.G n (par a (vOf v z))) (vOf v z)) :=
  d.ext.regular (d.physical ha hv hz.le (d.graph_strict n
    (slowPatch_label a (hv.trans_lt d.vroom) hz)).le) d.order d.length d.alg d.tests d.hA.le d.hV.le

theorem margins {q₀ : Bounds} (ha : q₀.A ≤ d.A) (hv : q₀.V ≤ d.V) (hz : q₀.Z ≤ d.Z) :
    FieldMargins p K d.Y q₀ :=
  d.tests.margins ((add_le_add_left ha _).trans_lt (d.fast.trans d.hA))
    ((add_le_add hv (mul_le_mul_of_nonneg_left hz d.kpos.le)).trans_lt (d.slow.trans d.hV))

end FrozenPlan

end FoldManifolds
