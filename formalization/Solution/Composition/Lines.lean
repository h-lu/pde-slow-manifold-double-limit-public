module
public import Solution.Composition.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From coordinate derivatives to strong mean value bounds and Fréchet derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem P_sum {n : ℕ} (hn : 0 < n) (u : X) :
    P n u = ∑ j ∈ Finset.range n, u j • axis j := by
  apply eq_of_coords
  intro k
  change _ = coeffCL k _
  rw [map_sum]
  simp [P_apply,keeps,pde,hn.ne',mul_ite]

theorem projected_hasDerivAt {f : ℝ → X} {v : X} {t : ℝ}
    (hd : ∀ j, HasDerivAt (fun s => f s j) (v j) t) {n : ℕ} (hn : 0 < n) :
    HasDerivAt (fun s => P n (f s)) (P n v) t := by
  simp only [P_sum hn]
  exact HasDerivAt.fun_sum fun j _ => (hd j).smul_const (axis j)

theorem coord_deriv_norm {f g : ℝ → X} {B : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, HasDerivAt (fun s => f s j) (g t j) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ B) :
    ‖f 1 - f 0‖ ≤ B := by
  refine le_of_tendsto ((P_tendsto (f 1)).sub (P_tendsto (f 0))).norm ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => P n (f t)) (f' := fun t => P n (g t))
    (fun t ht => (projected_hasDerivAt (hd t ht) hn).hasDerivWithinAt)
    (fun t ht => (norm_P_le _ _).trans (hb t ht))
    (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa using hm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → X}
  {A : V → V →L[ℝ] X} {S : Set V} {x y : V}

def LineDerivOn (f : V → X) (A : V → V →L[ℝ] X) (S : Set V) : Prop :=
  ∀ a v t, a + t • v ∈ S → ∀ j,
    HasDerivAt (fun s : ℝ => f (a + s • v) j) (A (a + t • v) v j) t

theorem LineDerivOn.bound (h : LineDerivOn f A S) (hc : Convex ℝ S)
    (hx : x ∈ S) (hy : y ∈ S) {B : ℝ} (hb : ∀ t ∈ S, ‖A t (y-x)‖ ≤ B) :
    ‖f y - f x‖ ≤ B := by
  have hh := coord_deriv_norm (f := fun t => f (x + t • (y-x)))
    (g := fun t => A (x + t • (y-x)) (y-x))
    (fun t ht => h _ _ _ (hc.add_smul_sub_mem hx hy ht))
    (fun t ht => hb _ (hc.add_smul_sub_mem hx hy ht))
  simpa only [one_smul,zero_smul,add_zero,add_sub_cancel] using hh

theorem LineDerivOn.hasFDerivAt (h : LineDerivOn f A S) (hs : S ∈ 𝓝 x)
    (ha : ContinuousAt A x) : HasFDerivAt f (A x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (ha (ball_mem_nhds (A x) hc)))
  filter_upwards [ball_mem_nhds x hr] with y hy
  let v := y-x
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    hsub ((convex_ball x r).add_smul_sub_mem (mem_ball_self hr) hy ht)
  have hh := coord_deriv_norm (f := fun t => f (x + t • v) - t • A x v)
    (g := fun t => (A (x + t • v) - A x) v) (B := c*‖v‖)
    (fun t ht j => by
      simpa only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul,sub_apply,one_mul,id] using!
        (h x v t (hm t ht).1 j).sub ((hasDerivAt_id' t).mul_const (A x v j)))
    (fun t ht => ((A _ - A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [mem_ball,dist_eq_norm] using (mem_ball.mp (hm t ht).2).le)
      (norm_nonneg _)))
  simpa only [v,one_smul,zero_smul,add_zero,add_sub_cancel,sub_zero,sub_right_comm] using hh


end FoldManifolds
