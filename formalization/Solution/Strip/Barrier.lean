module
public import Solution.Traverse.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar barriers near the negative entrance root
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}

structure EntryBand (p : Data) (d s τ c : ℝ) : Prop where
  room : ub p - s ∈ Ioo (-d) (ub p)
  top : ub p + s ∈ Ioo (ub p) 0
  time : τ ∈ Ioo 0 (p.b/4)
  margin : 0 < c
  lower : ∀ v ∈ Icc (p.b-τ) p.b, c < p.R.f (ub p-s,v,0)
  upper : ∀ v ∈ Icc (p.b-τ) p.b, p.R.f (ub p+s,v,0) < -c

theorem SectionBox.band (q : SectionBox p A V L B) (hr : Admissible p.R)
    (hd : |ub p| < d) (hA : d ≤ A) (hε : 0 < r) :
    ∃ s τ c, s < r ∧ τ < r ∧ EntryBand p d s τ c := by
  have h₁ := q.sections.negative
  have h₂ := (abs_lt.mp hd).1
  have h₃ := q.sections.1
  obtain ⟨s,hs,hs'⟩ := exists_between
    (lt_min hε (lt_min (show 0 < ub p+d by linarith) (neg_pos.mpr h₁)))
  simp only [lt_min_iff] at hs'
  have hx : ub p-s ∈ Icc (-A) A := ⟨by linarith,by linarith [q.apos]⟩
  have hy : ub p+s ∈ Icc (-A) A := ⟨by linarith,by linarith [q.apos]⟩
  have hu := abs_le.mp (hd.le.trans hA)
  have hv : p.b ∈ Icc (-V) V := ⟨by linarith [q.vpos],q.vertical.le⟩
  have hl := q.scalar.below hx hv (by
    rw [← q.scalar.left_root]; exact q.scalar.strict_left hr hx (by linarith) h₁)
  have ht := q.scalar.above hy hv (by
    rw [← q.scalar.left_root]; exact q.scalar.strict_left hr hu (by linarith) (by linarith))
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hl (neg_pos.mpr ht))
  have hfl := (hasDerivAt_fast_v ((q.box _ hx).2.2.2 _ hv).1).continuousAt
  have hft := (hasDerivAt_fast_v ((q.box _ hy).2.2.2 _ hv).1).continuousAt
  have h₄ : ∀ᶠ v in 𝓝 p.b, c < p.R.f (ub p-s,v,0) ∧ p.R.f (ub p+s,v,0) < -c :=
    (hfl.eventually (lt_mem_nhds (lt_min_iff.mp hc').1)).and
      (hft.eventually (gt_mem_nhds (by linarith [(lt_min_iff.mp hc').2])))
  obtain ⟨z,hz,hz'⟩ := Metric.mem_nhds_iff.mp h₄
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (lt_min hε (lt_min hz (show 0 < p.b/4 by positivity)))
  simp only [lt_min_iff] at hτ'
  have hi : Icc (p.b-τ) p.b ⊆ ball p.b z := by
    intro x hx
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  exact ⟨s,τ,c,hs'.1,hτ'.1,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨hτ,hτ'.2.2⟩,hc,fun _ hh => (hz' (hi hh)).1,fun _ hh => (hz' (hi hh)).2⟩


namespace EntryBand
variable (q : EntryBand p d s τ c)
include q

theorem pos : 0 < s := by linarith [q.top.1]

theorem trapped (h : PassageSigns p d σ H) (he : 0 < e)
    (hf : ScalarTrace p e u d δ f) (hδ : δ ≤ c) (h₀ : |f 0-ub p| < s)
    (ht : t ∈ Icc 0 u) (ht' : e*t ≤ τ) : |f t-ub p| < s := by
  have hb := h.sections.1
  have hv (z) (hz : z ∈ Icc 0 t) :
      clock p e z ∈ Icc (p.b-τ) p.b ∧ |clock p e z| ≤ p.b := by
    have h₁ := mul_nonneg he.le hz.1
    have h₂ := (mul_le_mul_of_nonneg_left hz.2 he.le).trans ht'
    unfold clock
    rw [abs_le]
    exact ⟨⟨by linarith,by linarith⟩,by linarith [q.time.2],by linarith⟩
  have hm : ub p-s < f t := hf.lower ht (by linarith [(abs_lt.mp h₀).1]) fun z hz =>
    ⟨h.cont _ _ (abs_le.mpr ⟨q.room.1.le,q.room.2.le.trans
      (h.sections.negative.le.trans h.width.le)⟩) (hv _ hz).2,
      hδ.trans_lt (q.lower _ (hv _ hz).1)⟩
  have hp : f t < ub p+s := hf.upper ht (by linarith [(abs_lt.mp h₀).2]) fun z hz =>
    ⟨h.cont _ _ (abs_le.mpr ⟨by linarith [q.room.1,q.pos],q.top.2.le.trans h.width.le⟩)
      (hv _ hz).2,(q.upper _ (hv _ hz).1).trans_le (neg_le_neg hδ)⟩
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem time_bound (h : PassageSigns p d σ H) (he : 0 < e)
    (hf : ScalarTrace p e u d δ f) (hδ : δ ≤ c) (h₀ : |f 0-ub p| < s)
    (hu : 0 ≤ u) (hh : 0 ≤ f u) : τ < e*u := by
  by_contra! hn
  have hi := q.trapped h he hf hδ h₀ (right_mem_Icc.mpr hu) hn
  linarith [(abs_lt.mp hi).2,q.top.2]

end EntryBand


end FoldManifolds
