module
public import Solution.Exit.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariance and local passage through each orbit's own exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e c t u K b C M H N E₀ δ a T : ℝ} {f : Chart}
  {m : Frame} {S : Family} {x : D} {v w : W} {τ : W → ℝ}

namespace CrossingChart
variable (q : CrossingChart p n e c m)
include q

theorem stays (hx : x ∈ domain p n m.τ) :
    MapsTo (orbit m x) (Icc x.fst (m.stop x)) (manifold p n m) :=
  fun _ hs => ⟨_,q.maps hx hs,rfl⟩

theorem invariant (h : CutDomain p l K b C) (he : 0 ≤ e) : Invariant p n e (manifold p n m) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨m.stop x-x.fst,fun t => orbit m x (t+x.fst),?_,
    (q.solution h he hx).restart h.order h.length he
      (left_mem_Icc.mpr (q.first hx).1.1),fun t ht => ?_⟩
  · dsimp only; rw [zero_add,(q.motion _ hx).orbit_start]
  · exact q.stays hx (show t+x.fst ∈ Icc x.fst (m.stop x) from
      ⟨le_add_of_nonneg_left ht.1,le_sub_iff_add_le.mp ht.2⟩)

theorem start_mem (hw : w ∈ ballN n p.r) : par 0 w ∈ domain p n m.τ :=
  ⟨hw,le_rfl,(q.exit w hw).time.1.le⟩

theorem scaled_mem (hw : w ∈ ballN n p.r) (s : unitInterval) :
    s.val*m.stop (par 0 w) ∈ Icc 0 (m.stop (par 0 w)) := by
  have hh : 0 ≤ m.stop (par 0 w) := (q.first (q.start_mem hw)).1.1
  exact ⟨mul_nonneg s.property.1 hh,mul_le_of_le_one_left hh s.property.2⟩

theorem reaches : reached p n m ⊆ manifold p n m := by
  intro y hy
  obtain ⟨w,hw,hy'⟩ := mem_iUnion₂.mp hy
  obtain ⟨s,rfl⟩ := hy'
  exact q.stays (q.start_mem hw) (q.scaled_mem hw s)

theorem arc (h : CutDomain p l K b C) (he : 0 ≤ e) (hw : w ∈ ballN n p.r) :
    Continuous (gamma m w) :=
  ((q.solution h he (q.start_mem hw)).1.1.continuous).comp_continuous
    (continuous_subtype_val.mul continuous_const) fun s => q.scaled_mem hw s

theorem cylinder_mem (hx : x ∈ domain p n m.τ) :
    x ∈ cylinder n (horizon p e) (2*p.r) :=
  ⟨⟨hx.2.1,(q.horizontal hx).le⟩,hx.1.1,by linarith [hx.1.2,norm_nonneg x.snd]⟩

theorem speeds (hc : 0 < c)
    (hg : Embedded n m.ψ (cylinder n (horizon p e) (2*p.r))) (hw : w ∈ ballN n p.r) :
    Speeds p n e c m.ψ (par (m.τ w) w) :=
  (q.exit _ hw).regular hc hw.1
    (hg.2 _ (q.cylinder_mem (x := par (m.τ w) w)
      ⟨hw,(q.exit _ hw).time.1.le,le_rfl⟩)).2.1

theorem passage (h : CutDomain p l K b C) (he : 0 ≤ e) (hc : 0 < c)
    (hg : Embedded n m.ψ (cylinder n (horizon p e) (2*p.r)))
    (hH : 0 ≤ H) (hb : BiLip H m.ψ (cylinder n (horizon p e) (2*p.r)))
    (hr : ∀ w ∈ ballN n p.r, RegularLevel n m.ψ (par 0 w) bMean) :
    LocalPassage p n e c m := by
  refine ⟨hg.mono hb hH (fun _ hx => q.cylinder_mem hx),q.invariant h he,q.reaches,?_,?_⟩
  · intro w hw
    have hu := q.exit _ hw
    exact ⟨hr _ hw,q.regular _ hw,hu.time.1,hu.time.2,hu.negative,hu.first,
      q.speeds hc hg hw,q.arc h he hw⟩
  · intro x hx
    refine ⟨(q.inside hx).1,(q.inside hx).2,q.motion _ hx,(q.first hx).1.2,q.solution h he hx,
      q.maps hx,?_⟩
    have ha := q.speeds hc hg (q.last_label hx)
    rw [← q.terminal hx] at ha
    exact ha

end CrossingChart


end FoldManifolds
