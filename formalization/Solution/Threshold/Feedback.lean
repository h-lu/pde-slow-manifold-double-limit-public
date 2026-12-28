module
public import Solution.Threshold.Contact
public import Solution.Reduced.Singular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear slow feedback on the full lower branch of a fixed section graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {S : Family} {k : Critical} {d : Bounds} {K Y M t R : ℝ} {v : X} {w : W}

theorem SectionGraph.state_bounds (hg : SectionGraph p Y pde d k)
    (hv : InBranch d k v) :
    |aMinus k v| < d.A ∧ ‖k.G (par (aMinus k v) v)‖ < Y ∧
    ‖k.G (par (aMinus k v) v)‖ ≤ d.C * ‖tail v‖ := by
  have ha := (hg.2.2.2.2.2.2.2.2.2.1 v (P_pde v) hv).1
  have hz : tail v ∈ ballN pde d.Z := ⟨clip_pde _,hv.2.1⟩
  have hh := (((hg.2.2.2.2.2.2.2.1 _ hz).2.2 _ ha).2.2.2.2 _ hv.1).2.2.2.2.1
  have hi := hg.lipschitz_G ha hv.1 hv.2.1
  rw [vOf_decompose] at hh hi
  exact ⟨ha,hh,hi⟩

theorem SectionGraph.slow_feedback (hg : SectionGraph p Y pde d k)
    (hs : Sections p) (hh : 1/2 < p.h) (hL : 0 < p.L) (ha : AlgebraBound p K)
    (hr : 0 < p.r) (hY : 0 < Y) (hf : FieldMargins p K Y d) :
    ∃ M ≥ 0, ∀ v, InBranch d k v → ∀ x : X,
      (∀ j, x j = slow p pde 0 (pt (U k v) v) j) → ‖Q x‖ ≤ M*‖tail v‖ := by
  have hk := one_pos.trans_le ha.1
  have ha' := max_lt hg.2.2.2.1 hg.2.2.1
  have hv' := hg.2.2.2.2.2.1
  have hA := (abs_nonneg _).trans_lt hg.2.2.2.1
  have hV := hs.1.trans hv'
  have hZ : 0 < d.Z := by linarith [hg.2.2.2.2.2.2.1]
  have hC := hg.2.1
  obtain ⟨A,hA',V,hV',L,hl,hg',b,hb⟩ := hf
  have ht : SectionBox p A V L b :=
    ⟨hs,by linarith [mul_pos hk hY],by linarith [mul_pos hk hZ],hl,hg',hb⟩
  obtain ⟨g,he⟩ := ht.extend (by positivity : 0 < d.A+K*Y) hA'
    (by positivity : 0 < d.V+K*d.Z) hV'
  let D := K * (d.A + Y + (d.V + d.Z)) + 1
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨N,hN⟩ := composeX_global_bounds hh hL ha he.slow hd 0 1
  have hn := hN.nn
  refine ⟨N*(d.C+1),by positivity,fun v hv x hx => ?_⟩
  let a := aMinus k v
  let y := k.G (par a v)
  let u := pt (U k v) v
  let u₀ := pt (flat a) (flat (v 0))
  obtain ⟨ha₀,hy,hy'⟩ := hg.state_bounds hv
  change |a| < d.A at ha₀
  change ‖y‖ < Y at hy
  have hv₀ := hv.1
  have hz := hv.2.1
  have hvd : flat (v 0) + ext (tail v) = v := vOf_decompose v
  have hp : PhysicalBox p (d.A+K*Y) (d.V+K*d.Z) u := by
    have ht' := physical_flat hh hL ha
      (add_le_add ha₀.le (mul_le_mul_of_nonneg_left hy.le hk.le))
      (add_le_add hv₀.le (mul_le_mul_of_nonneg_left
        ((norm_ext _).trans_le hz.le) hk.le))
    rw [hvd] at ht'
    exact ht'
  have hi : Q x = Q (composeX p g.g 0 u) := by
    apply eq_of_coords
    intro j
    rw [Q_apply,Q_apply]
    by_cases hj : j = 0
    · simp [hj]
    rw [ite_eq_right hj,ite_eq_right hj,hx,slow,ite_eq_right hj,
      ite_eq_left (show keeps pde j from Or.inl rfl),(he.modes hp).2,
      composeX,pack_apply (composeX_global hh hL ha he.slow 0 _).1]
  have hv₁ : ‖v‖ < d.V+d.Z := by
    have hv₂ := norm_add_le (flat (v 0)) (ext (tail v))
    rw [hvd,norm_flat,norm_ext] at hv₂
    exact hv₂.trans_lt (add_lt_add hv₀ hz)
  have hu : u ∈ fieldRegion K D 0 := by
    have hh₁ : ‖u.fst‖ < d.A+Y := (norm_add_le (flat a) y).trans_lt
      (add_lt_add ((norm_flat _).trans_lt ha₀) hy)
    refine ⟨?_,?_,by simpa using hd.le⟩
    · unfold D; linarith [mul_pos hk hV,mul_pos hk hZ,mul_lt_mul_of_pos_left hh₁ hk]
    · change K*‖v‖ < D
      unfold D; linarith [mul_pos hk hA,mul_pos hk hY,mul_lt_mul_of_pos_left hv₁ hk]
  have hu₀ : u₀ ∈ fieldRegion K D 0 := by
    simp only [u₀,fieldRegion,mem_ofPred_eq,pt_fst,pt_snd,norm_flat,abs_zero]
    refine ⟨?_,?_,hd.le⟩ <;> unfold D <;>
      linarith [mul_pos hk hA,mul_pos hk hY,mul_pos hk hV,mul_pos hk hZ,
        mul_lt_mul_of_pos_left ha₀ hk,mul_lt_mul_of_pos_left hv₀ hk]
  have h₀ : Q (composeX p g.g 0 u₀) = 0 := by
    rw [show u₀ = pt (flat a) (flat (v 0)) from rfl,composeX_flat hh hL]
    simp [Q]
  have hu' : ‖u - u₀‖ ≤ (d.C+1)*‖tail v‖ := by
    change ‖pt (flat a + y) v - pt (flat a) (flat (v 0))‖ ≤ _
    rw [pt_sub,add_sub_cancel_left,show v - flat (v 0) = ext (tail v) from
      sub_eq_iff_eq_add'.mpr hvd.symm,add_mul,one_mul]
    exact (norm_pt_le _ _).trans (add_le_add hy' (norm_ext _).le)
  have hbound := (norm_Q_le _).trans (hN.diff (fieldRegion_convex hk.le D 0) hu₀ hu)
  rw [Q_sub,h₀,sub_zero,← hi] at hbound
  rw [mul_assoc]
  exact hbound.trans (mul_le_mul_of_nonneg_left hu' hn)

end FoldManifolds
