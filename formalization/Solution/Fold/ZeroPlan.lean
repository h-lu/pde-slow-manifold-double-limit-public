module
public import Solution.Fold.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rank-uniform C³ zero graph and its horizontal section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ}

structure ZeroPlan (d : FrozenPlan p K) where
  Z : ℝ
  C : ℝ
  m : ℝ
  range : Z ∈ Ioc 0 d.Z
  pos : 0 < C
  root : ∀ n, ImplicitZero (meanDomain d.A Z) d.V m (d.velocity n) (d.B n)
  jets : ∀ n, JetBounds (meanDomain d.A Z) 3 C (d.B n)

theorem FrozenPlan.zeroPlan (d : FrozenPlan p K) : Nonempty (ZeroPlan d) := by
  obtain ⟨U,hu,m,_,hm⟩ := d.vertical_zero
  obtain ⟨M,_,hM⟩ := d.velocity_jets
  have hs (x) (hx : x ∈ meanDomain d.A U) : ‖x‖ ≤ d.A+U :=
    (norm_par_le x.fst x.snd).trans (add_le_add hx.1.le hx.2.le)
  have hv (n x) (hx : x ∈ meanDomain d.A U) : (x,d.B n x) ∈ speedDomain d.A d.V d.Z :=
    ⟨hx.1.le,hx.2.trans_le hu.2,((hm n).size _ hx).le⟩
  obtain ⟨C,hC⟩ := implicit_uniform (k := 2) (meanDomain_open _ _)
    (add_nonneg d.apos.le hu.1.le) hs d.vpos.le hm hM hv
  exact ⟨U,C+1,m,hu,lt_add_of_le_of_pos (hC 0).nn one_pos,hm,
    fun n => (hC n).mono le_rfl (lt_add_one C).le⟩

namespace ZeroPlan
variable {d : FrozenPlan p K} (h : ZeroPlan d) {a v : ℝ} {z : W} {n : ℕ}

theorem flat_mem (ha : |a| < d.A) : par a 0 ∈ meanDomain d.A h.Z :=
  ⟨ha,by simpa using h.range.1⟩

theorem zero_iff (n : ℕ) (ha : |a| < d.A) (hz : ‖z‖ < h.Z) (hv : |v| < d.V) :
    d.speed n (par a (vOf v z)) = 0 ↔ v = d.B n (par a z) := by
  have hx : par a z ∈ meanDomain d.A h.Z := ⟨ha,hz⟩
  rw [← d.velocity_eq _ ha.le hv.le (hz.trans_le h.range.2)]
  exact ⟨fun he => ((h.root n).unique _ hx _ hv he).symm,fun he => he.symm ▸ (h.root n).root _ hx⟩

include h
theorem flat (n : ℕ) (ha : |a| < d.A) : d.B n (par a 0) = d.b a := by
  have hv := d.range a (abs_le.mp ha.le)
  refine (h.root n).unique _ (h.flat_mem ha) _ hv ?_
  rw [d.velocity_flat n ha.le hv.le]
  exact ((d.scalar.graph _ (abs_le.mp ha.le)).2.2.2 _ (abs_le.mp hv.le)).2.1.mpr rfl

theorem tangent (n : ℕ) {x : D} (hx : x ∈ meanDomain d.A h.Z) (w : D) :
    fderiv ℝ (d.velocity n) (x,d.B n x) (w,fderiv ℝ (d.B n) x w) = 0 := by
  obtain ⟨_,_,hm⟩ := d.velocity_jets
  have hi : (x,d.B n x) ∈ speedDomain d.A d.V d.Z :=
    ⟨hx.1.le,hx.2.trans_le h.range.2,((h.root n).size _ hx).le⟩
  exact (h.root n).tangent (k := 2) (meanDomain_open _ _) hx ((hm n).smooth _ hi) w

theorem fluctuation_derivative (n : ℕ) (ha : |a| < d.A) (z : W) :
    fderiv ℝ (d.B n) (par a 0) (par 0 z) = 0 := by
  have hx := h.flat_mem ha
  have hv := d.range a (abs_le.mp ha.le)
  have ht := h.tangent n hx (par 0 z)
  rw [h.flat n ha,d.velocity_diff_flat n ha.le hv.le,par_fst,mul_zero,zero_add] at ht
  have he := ((d.scalar.graph _ (abs_le.mp ha.le)).2.2.2 _ (abs_le.mp hv.le)).2.2 rfl
  exact (mul_eq_zero.mp ht).resolve_left he.ne

theorem perturbation (n : ℕ) (ha : |a| < d.A) (hz : ‖z‖ < h.Z) :
    |d.B n (par a z) - d.b a| ≤ h.C*‖z‖^2 := by
  have ht := (h.jets n).remainder (meanDomain_convex _ _) (h.flat_mem ha)
    (show par a z ∈ meanDomain d.A h.Z from ⟨ha,hz⟩)
  rw [par_sub,sub_self,sub_zero,h.fluctuation_derivative n ha,sub_zero,par_norm,
    h.flat n ha,Real.norm_eq_abs] at ht
  exact ht

end ZeroPlan

end FoldManifolds

