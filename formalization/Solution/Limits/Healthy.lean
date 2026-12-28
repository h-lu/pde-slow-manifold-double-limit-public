module
public import Solution.Limits.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for the full stopped sets, reached sets and singular families
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

theorem pair_norm_le {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (x : WithLp 2 (Y × Z)) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd)]

theorem norm_pt_le (u v : X) : ‖pt u v‖ ≤ ‖u‖ + ‖v‖ := pair_norm_le (pt u v)

theorem norm_par_le (t : ℝ) (w : W) : ‖par t w‖ ≤ |t| + ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact pair_norm_le (par t w)

theorem clip_tail (n : ℕ) (x : X) : clip n (tail x) = tail (P n x) := by
  exact eq_of_coords fun j => by simp [clip_apply,P_apply]

variable {p : Data} {S : Family} {k : Critical} {d : Bounds} {m : Frame}
  {n : ℕ} {e c C Y : ℝ} {w : W} {v : X}

theorem unionArcs_mem {f : W → Arc} (hw : w ∈ ballN n p.r) (t : unitInterval) :
    f w t ∈ unionArcs p n f :=
  mem_iUnion₂.mpr ⟨w,hw,t,rfl⟩

theorem unionArcs_nonempty (hr : 0 < p.r) (n : ℕ) (f : W → Arc) :
    (unionArcs p n f).Nonempty :=
  ⟨_,unionArcs_mem (zero_mem_ballN _ hr) 0⟩

theorem BiLip.bounded_image {K : ℝ} {f : Chart} {V : Set D} (h : BiLip K f V)
    (hk : 0 < K) (hv : Bornology.IsBounded V) : Bornology.IsBounded (f '' V) := by
  obtain ⟨d,hd⟩ := Metric.isBounded_iff.mp hv
  rw [Metric.isBounded_iff]
  refine ⟨K*d,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [dist_eq_norm]
  exact (h x hx y hy).2.trans (mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using hd hx hy) hk.le)

theorem cylinder_bounded (n : ℕ) (t r : ℝ) : Bornology.IsBounded (cylinder n t r) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨t+r,fun x hx => (pair_norm_le x).trans ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1.1]
  exact add_le_add hx.1.2 hx.2.2.le

theorem LocalPassage.subset_cylinder (h : LocalPassage p n e c m) (hr : 0 < p.r) :
    domain p n m.τ ⊆ cylinder n (horizon p e) (2*p.r) := by
  rintro x ⟨hx,hx'⟩
  have hh := (h.2.2.2.1 x.snd hx).2.2.2.1
  exact ⟨⟨hx'.1,hx'.2.trans hh.le⟩,hx.1,hx.2.trans (by linarith)⟩

theorem LocalPassage.healthy (h : LocalPassage p n e c m) (hr : 0 < p.r)
    {K : ℝ} (hk : 0 < K) (hb : BiLip K m.ψ (cylinder n (horizon p e) (2*p.r))) :
    FoldManifolds.healthy (manifold p n m) ∧ FoldManifolds.healthy (reached p n m) := by
  have hne : (reached p n m).Nonempty := unionArcs_nonempty hr _ _
  have hb' : Bornology.IsBounded (manifold p n m) :=
    (hb.bounded_image hk (cylinder_bounded _ _ _)).subset
      (image_mono (h.subset_cylinder hr))
  exact ⟨⟨hne.mono h.2.2.1,hb'⟩,hne,hb'.subset h.2.2.1⟩

theorem PartA.healthy (h : PartA p S) (hr : 0 < p.r) (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    FoldManifolds.healthy (manifold p n (S.m e n)) ∧
    FoldManifolds.healthy (reached p n (S.m e n)) := by
  obtain ⟨_,_,_,⟨_,_,_,_,hl⟩,hf⟩ := h
  obtain ⟨K,hk,_,_,hB,_⟩ := hf e he
  exact (hl e he n).1.healthy hr hk (hB n).2

/-- Bounds shared by both frozen graph formulations. The exhaustiveness
conditions remain distinct and are not used in these norm estimates. -/
structure GraphBounds (p : Data) (n : ℕ) (d : Bounds) (k : Critical) : Prop where
  exit : p.ρ < d.A
  fold : ∀ z ∈ ballN n d.Z, |k.af z| < d.A
  lower : ∀ v, P n v = v → InBranch d k v → |aMinus k v| < d.A
  fast : ∀ z ∈ ballN n d.Z, ∀ a, |a| < d.A → ∀ b, |b| < d.V →
    Smooth3 d.C k.G (par a (vOf b z))

theorem FrozenGraph.bounds (h : FrozenGraph p n d k) : GraphBounds p n d k := by
  obtain ⟨_,_,hρ,_,_,_,_,h₁,_,h₂,_⟩ := h
  exact ⟨hρ,fun _ hz => (h₁ _ hz).1,fun _ hv hv' => (h₂ _ hv hv').1,
    fun _ hz _ ha _ hb => (((h₁ _ hz).2.2 _ ha).2.2.2.2 _ hb).1⟩

theorem SectionGraph.bounds (h : SectionGraph p Y n d k) : GraphBounds p n d k := by
  obtain ⟨_,_,hρ,_,_,_,_,h₁,_,h₂,_⟩ := h
  exact ⟨hρ,fun _ hz => (h₁ _ hz).1,fun _ hv hv' => (h₂ _ hv hv').1,
    fun _ hz _ ha _ hb => (((h₁ _ hz).2.2 _ ha).2.2.2.2 _ hb).1⟩

theorem InBranch.tail (h : InBranch d k v) (hv : P n v = v) :
    FoldManifolds.tail v ∈ ballN n d.Z :=
  ⟨by rw [clip_tail,hv],h.2.1⟩

theorem GraphBounds.arc_point (h : GraphBounds p n d k) (hb : InBranch d k v)
    (hv : P n v = v) {a : ℝ} (ha : |a| < d.A) :
    ‖pt (surface k a v) v‖ ≤ d.A + d.C + (d.V + d.Z) := by
  have hg := h.fast _ (hb.tail hv) a ha _ hb.1
  rw [vOf_decompose] at hg
  have hm := hg.2 0 (by decide)
  rw [norm_iteratedFDeriv_zero] at hm
  refine (norm_pt_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_add_le _ _).trans (add_le_add (by rw [norm_flat]; exact ha.le) hm)
  · calc
      ‖v‖ = ‖flat (v 0) + ext (tail v)‖ := congrArg norm (vOf_decompose v).symm
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_flat,norm_ext]; exact add_le_add hb.1.le hb.2.1.le)


theorem Reduced.in_branch (h : Reduced p n d k w) {t : ℝ} (ht : t ∈ Icc 0 (k.T w)) :
    InBranch d k (k.red w t) ∧ P n (k.red w t) = k.red w t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hv,_⟩ := h
  exact ⟨(hv t ht).1,(hv t ht).2.1⟩

theorem GraphBounds.arc (h : GraphBounds p n d k) (hb : 0 < p.b)
    (hr : Reduced p n d k w) (t : unitInterval) :
    ‖singularArc p k w t‖ ≤ d.A + d.C + (d.V + d.Z) := by
  have hT : 0 < k.T w := (half_pos hb).trans hr.1
  unfold singularArc
  split
  next ht =>
    have hl := t.property.1
    have h₁ : 2*t.val*k.T w ∈ Icc 0 (k.T w) :=
      ⟨by positivity, mul_le_of_le_one_left hT.le (by linarith)⟩
    obtain ⟨hv,hv'⟩ := hr.in_branch h₁
    exact h.arc_point hv hv' (h.lower _ hv' hv)
  next ht =>
    obtain ⟨hv,hv'⟩ := hr.in_branch (right_mem_Icc.mpr hT.le)
    have hm : |foldA k w| < d.A := h.fold _ (hv.tail hv')
    have hρ : |foldA k w| < p.ρ/4 := hr.2.2.2.2.2.2.1
    have h₀ : foldA k w < p.ρ := by linarith [le_abs_self (foldA k w),abs_nonneg (foldA k w)]
    have hl : 0 ≤ 2*t.val-1 := by linarith
    have hu : 2*t.val-1 ≤ 1 := by linarith [t.property.2]
    have hd := sub_nonneg.mpr h₀.le
    apply h.arc_point hv hv'
    rw [abs_lt]
    constructor
    · linarith [(abs_lt.mp hm).1,mul_nonneg hl hd]
    · linarith [h.exit,mul_le_of_le_one_left hd hu]

theorem GraphBounds.healthy (h : GraphBounds p n d k) (hb : 0 < p.b) (hr : 0 < p.r)
    (hR : ∀ w ∈ ballN n p.r, Reduced p n d k w) :
    FoldManifolds.healthy (singularSet p n k) := by
  refine ⟨unionArcs_nonempty hr _ _,isBounded_iff_forall_norm_le.mpr
    ⟨d.A+d.C+(d.V+d.Z),fun x hx => ?_⟩⟩
  obtain ⟨w,hw,t,rfl⟩ := mem_iUnion₂.mp hx
  exact h.arc hb (hR w hw) t

theorem Core.healthy (h : Core p S) (hb : 0 < p.b) (hr : 0 < p.r) (n : ℕ) :
    FoldManifolds.healthy (singularSet p n (S.crit n)) := by
  obtain ⟨d,hd⟩ := h.2.2.2.2.2
  exact (hd n).1.bounds.healthy hb hr (fun w hw => ((hd n).2 w hw).1)

theorem SectionCore.healthy (h : SectionCore p C S) (hb : 0 < p.b) (hr : 0 < p.r) (n : ℕ) :
    FoldManifolds.healthy (singularSet p n (S.crit n)) := by
  obtain ⟨d,Y,_,_,hd⟩ := h.2.2.2.2.2
  exact (hd n).1.bounds.healthy hb hr (fun w hw => ((hd n).2 w hw).1)

end FoldManifolds

