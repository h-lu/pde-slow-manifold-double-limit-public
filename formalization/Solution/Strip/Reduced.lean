module
public import Solution.Strip.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise strip bounds for all ranks of the reduced problem
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K B r R c C δ t : ℝ} {d : FrozenPlan p K}
  {h : BranchPlan d} {κ : ℕ → Critical} {S : Family} {n : ℕ} {w : W}

variable {x : E} {a l : ℝ}

theorem inPatch_close (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K) (he : K * ‖x - rootState p‖ < l) :
    InPatch p l x := by
  have hk := zero_le_one.trans ha.1
  intro s _
  have hf := (ha.2.1 (x-rootState p).fst s).trans_lt ((mul_le_mul_of_nonneg_left
    (WithLp.norm_fst_le _ (x-rootState p)) hk).trans_lt he)
  have hg := (ha.2.1 (x-rootState p).snd s).trans_lt ((mul_le_mul_of_nonneg_left
    (WithLp.norm_snd_le _ (x-rootState p)) hk).trans_lt he)
  simp only [rootState,WithLp.sub_fst,WithLp.sub_snd,pt_fst,pt_snd,
    field_sub p hh hL,field_flat p] at hf hg
  exact ⟨hf,hg⟩

theorem BranchPlan.fluctuation (f : BranchPlan d) :
    ∃ D > 0, ∀ n w, ∀ q : SlowTrace f δ n w, ∀ t ∈ Icc 0 (2*p.b), ‖q.y t‖ ≤ D*‖w‖ := by
  obtain ⟨k,_,hh⟩ := f.load_control
  refine ⟨_,Real.sqrt_pos.mpr (Real.exp_pos ((1+k^2)*(2*p.b))),fun n w q t ht => ?_⟩
  simpa only [norm_ext] using q.heat.energy_growth (fun t _ => (hh n).2 t _) ht

theorem CriticalSeries.reduced_strip (q : CriticalSeries h R c C δ κ) (hl : 0 < l) :
    ∃ a ∈ Ioo 0 (p.b/4), ∀ n, ∀ w ∈ ballN n a, ∀ t ∈ Icc 0 a,
      InPatch p l (pt (U (κ n) ((κ n).red w t)) ((κ n).red w t)) := by
  obtain ⟨D,hD,hg⟩ := h.fluctuation (δ := δ)
  have hb := d.tests.sections.1
  let N := K*(h.launchSlope+d.C+1)*(1+D)
  have hn : 0 < N := by
    have := h.launchSlope_pos
    have := (d.graph_jets 0).nn
    have := d.kpos
    unfold N; positivity
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min q.radius (lt_min
    (show 0 < p.b/4 by positivity) (div_pos hl hn)))
  simp only [lt_min_iff] at ha'
  obtain ⟨h₁,h₂,h₃⟩ := ha'
  refine ⟨a,⟨ha,h₂⟩,fun n w hw t ht => ?_⟩
  obtain ⟨f,hf,_⟩ := q.path n w ⟨hw.1,hw.2.trans h₁⟩
  have ht' : t ∈ Icc 0 f.T := ⟨ht.1,by linarith [ht.2,f.time_bounds.1]⟩
  have hv : ‖f.path t-flat p.b‖ ≤ (1+D)*a := by
    rw [SlowTrace.path,add_sub_right_comm,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hg n w f _ (f.within ht')).trans
      (mul_le_mul_of_nonneg_left hw.2.le hD.le)))
    rw [← show flat (p.b-t-p.b) = flat (p.b-t)-flat p.b from flatLI.map_sub _ _,
      norm_flat,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ht.1]
    exact ht.2
  rw [hf]
  have hu : U (κ n) (f.path t) = h.field n (f.path t) := by rw [q.crit n]; rfl
  rw [hu]
  apply inPatch_close d.order d.length d.alg
  have hc := h.launch_field (f.in_strip ht')
  have hh : ‖pt (h.field n (f.path t)) (f.path t)-rootState p‖ ≤
      (h.launchSlope+d.C+1)*((1+D)*a) := by
    rw [rootState,pt_sub,add_mul,one_mul]
    refine (pair_norm_le _).trans (add_le_add (hc.trans (mul_le_mul_of_nonneg_left hv ?_)) hv)
    exact add_nonneg h.launchSlope_pos.le (d.graph_jets n).nn
  have hi := (lt_div_iff₀ hn).mp h₃
  exact (mul_le_mul_of_nonneg_left hh d.kpos.le).trans_lt (by unfold N at hi; linarith)

end FoldManifolds
