module
public import Solution.Fold.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common height interval extending strictly beyond the prescribed entrance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ} {d : FrozenPlan p K}

structure BranchPlan (d : FrozenPlan p K) extends FoldPlan d where
  A : ℝ
  T : ℝ
  H : ℝ
  Z₀ : ℝ
  upper : max |ub p| p.ρ < A
  withinA : A ≤ d.A
  length : |ub p| < T
  vertical : p.b < H
  room : Z₀ ∈ Ioc 0 rad
  width : ∀ n z, ‖z‖ < Z₀ → |toFoldPlan.af n z| + T < A
  reach : ∀ n z, ‖z‖ < Z₀ → H < toFoldPlan.rise n z T
  entrance : ∀ n z, ‖z‖ < Z₀ → p.b-toFoldPlan.level n z ∈ Ioo 0 H
  exit : ∀ n z, ‖z‖ < Z₀ → |toFoldPlan.af n z| < p.ρ/4

namespace FoldPlan
variable (h : FoldPlan d) {T A : ℝ} {z : W}

theorem rise_flat (n : ℕ) (h₀ : 0 ≤ T) (ht : T < d.A) :
    h.rise n 0 T = d.b (-T) := by
  rw [rise,af_zero,level_zero,zero_sub,sub_zero,h.flat _ (by rw [abs_neg,abs_of_nonneg h₀]; exact ht)]

theorem rise_base (n : ℕ) : h.rise n 0 |ub p| = p.b := by
  have hs := d.tests.sections
  have ha := (le_max_left _ _).trans_lt d.upper
  rw [h.rise_flat n (abs_nonneg _) ha,abs_of_neg hs.negative,neg_neg]
  have hb : p.b ∈ Icc (-d.V) d.V := abs_le.mp (by rw [abs_of_pos hs.1]; exact d.vertical.le)
  exact (((d.scalar.graph _ (abs_le.mp ha.le)).2.2.2 _ hb).2.1.mp hs.base.2).symm

include h in
theorem rise_above (hT : |ub p| < T) (ht : T < d.A) : p.b < d.b (-T) := by
  have hp := (abs_nonneg _).trans hT.le
  have hz : ‖(0:W)‖ < h.rad := by simpa using h.rpos
  have hi := h.rise_increase (n := 0) hz (show |h.af 0 0| + T < d.A by simpa using ht)
    ⟨abs_nonneg _,hT.le⟩ ⟨hp,le_rfl⟩ hT.le
  rw [h.rise_base,h.rise_flat _ hp ht] at hi
  exact sub_pos.mp ((mul_pos (half_pos h.cpos) (sub_pos.mpr
    (pow_lt_pow_left₀ hT (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)))).trans_le hi)

theorem rise_close (n : ℕ) (hz : ‖z‖ < h.rad) (h₀ : 0 ≤ T) (ht : |h.af n z|+T < d.A) :
    |h.rise n z T - d.b (-T)| ≤ (h.bendLip+h.bendLip)*‖z‖ := by
  have hp := (le_add_of_nonneg_left (abs_nonneg (h.af n z))).trans_lt ht
  have hz' : ‖(0:W)‖ < h.rad := by simpa using h.rpos
  have hx := h.inside (h.in_range ht ⟨h₀,le_rfl⟩) hz
  have hw := h.inside (show |-T| < d.A by rw [abs_neg,abs_of_nonneg h₀]; exact hp) hz'
  have hh := (h.jets n).diff (meanDomain_convex _ _) hw hx
  rw [par_sub,sub_zero,sub_neg_eq_add,sub_add_cancel,Real.norm_eq_abs,h.flat _ (by
    rw [abs_neg,abs_of_nonneg h₀]; exact hp)] at hh
  have he := h.af_lipschitz n hz hz'
  have hg := h.level_lipschitz n hz hz'
  rw [af_zero,sub_zero,sub_zero] at he
  rw [level_zero,sub_zero,sub_zero] at hg
  have hi : ‖par (h.af n z) z‖ ≤ (h.C/h.c+1)*‖z‖ := by
    rw [add_mul,one_mul]; exact (norm_par_le _ _).trans (add_le_add_left he _)
  rw [mul_assoc] at hg
  rw [rise,sub_right_comm,add_mul,bendLip,mul_assoc]
  exact (abs_sub _ _).trans (add_le_add (hh.trans (mul_le_mul_of_nonneg_left hi h.pos.le)) hg)

include h in
theorem branch (ha : max |ub p| p.ρ < A) (ha' : A ≤ d.A) : ∃ b : BranchPlan d, b.A = A := by
  obtain ⟨T,hT,hT'⟩ := exists_between ((le_max_left _ _).trans_lt ha)
  have ht := (abs_nonneg _).trans_lt hT
  obtain ⟨H,hH,hH'⟩ := exists_between (h.rise_above hT (hT'.trans_le ha'))
  let D := min (min p.b (H-p.b)) (min (A-T) (p.ρ/4))
  have hb := d.tests.sections.1
  have hρ := d.tests.sections.2.1
  have hp : 0 < D := lt_min (lt_min hb (sub_pos.mpr hH))
    (lt_min (sub_pos.mpr hT') (by positivity))
  have h₁ : ∀ᶠ r in 𝓝 (0:ℝ), h.foldBound*r^2 < D :=
    (show Continuous (fun r : ℝ => h.foldBound*r^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hp))
  have h₂ : ∀ᶠ r in 𝓝 (0:ℝ), (h.bendLip+h.bendLip)*r < d.b (-T)-H :=
    (show Continuous (fun r : ℝ => (h.bendLip+h.bendLip)*r) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using sub_pos.mpr hH'))
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  let Z := min δ h.rad
  have hZ : Z ∈ Ioc 0 h.rad := ⟨lt_min hδ h.rpos,min_le_right _ _⟩
  have hd {z : W} (n : ℕ) (hz : ‖z‖ < Z) : |h.af n z| + |h.level n z| < D :=
    (h.displacement n (hz.trans_le hZ.2)).trans_lt (he (by
      rw [Real.dist_eq,sub_zero,abs_norm]; exact hz.trans_le (min_le_left _ _))).1
  have hw (n : ℕ) (z : W) (hz : ‖z‖ < Z) : |h.af n z| + T < A := by
    have hi := (hd n hz).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith [abs_nonneg (h.level n z)]
  refine ⟨⟨h,A,T,H,Z,ha,ha',hT,hH,hZ,hw,fun n z hz => ?_,fun n z hz => ?_,fun n z hz => ?_⟩,rfl⟩
  · have hi := (h.rise_close n (hz.trans_le hZ.2) ht.le ((hw n z hz).trans_le ha')).trans_lt
      (he (by rw [Real.dist_eq,sub_zero,abs_norm]; exact hz.trans_le (min_le_left _ _))).2
    linarith [(abs_lt.mp hi).1]
  · have hi := (le_add_of_nonneg_left (abs_nonneg _)).trans_lt
      ((hd n hz).trans_le (min_le_left _ _))
    obtain ⟨hl,hr⟩ := lt_min_iff.mp hi
    exact ⟨by linarith [(abs_lt.mp hl).2],by linarith [(abs_lt.mp hr).1]⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt
      ((hd n hz).trans_le ((min_le_right _ _).trans (min_le_right _ _)))

end FoldPlan

end FoldManifolds
