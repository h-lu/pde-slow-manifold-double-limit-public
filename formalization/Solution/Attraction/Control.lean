module
public import Solution.Attraction.Plan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small perturbations of the entrance state and their passage estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}
variable {w z : W} {X₀ : X} {S : Family} {m : Frame} {ι θ T₀ : ℝ}

theorem CutDomain.horizon_steps (h : CutDomain p l K b C) (he : 0 < e) :
    Icc 0 (horizon p e) ⊆ stepInterval p e := by
  apply Icc_subset_Icc (past_bounds p h.order e).2.le
  unfold horizon last
  field_simp
  linarith [h.entry]

theorem CutDomain.from_entry (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hw : clip n w = w) (hu : P n X₀ = X₀) :
    ∃ Y : Path, Y 0 = pt X₀ (atBase p w) ∧ Extended p n e 0 (horizon p e) (Y-meanPath p e) := by
  have hf : fluc n (centeredEntry X₀ w) := ⟨⟨hu,by
    change P n (ext w) = ext w; rw [← ext_clip,hw]⟩,ext_zero_apply _⟩
  have hi := testEnd_mem h.entry he.1
  obtain ⟨Z,_,hz,hz',_⟩ := h.solve he (hi.1.trans hi.2).le (h.horizon_steps he.1) hf
  refine ⟨Z+meanPath p e,?_,by rw [add_sub_cancel_right]; exact hz'⟩
  rw [Pi.add_apply,hz,centeredEntry,meanPath,clock,mul_zero,sub_zero,pt_add,add_zero,atBase,vOf,
    add_comm (ext w)]

namespace TrackPlan
variable (q : TrackPlan p l K b C M H)
def err := phaseLip p l b C*q.r
def costN := shadowCost p l b C q.γ

theorem start : ∃ s, q.startRadius s := by
  obtain ⟨r,hr⟩ := q.crossing.radius
  have hu := (le_max_left _ _).trans q.band.size.le
  have hf := q.band.cont (ub p) p.b hu (abs_of_pos q.band.sections.1).le
  have hc : ContinuousAt (fun x => |p.R.f (aMean x,p.b,0)|) (rootState p) := by
    rw [← aMean_root p] at hf
    exact (hf.continuousAt.comp (f := fun x => (aMean x,p.b,(0:ℝ)))
      (aMeanCL.continuous.continuousAt.prodMk continuousAt_const)).abs
  have hh := hc.eventually (gt_mem_nhds (show |p.R.f (aMean (rootState p),p.b,0)| < q.δ/2 by
    rw [aMean_root,q.band.sections.base.2,abs_zero]; exact half_pos q.band.radius))
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp hh
  let v := min r (s/2)
  have hv : 0 < v := lt_min hr.pos (half_pos hs)
  have hv' : v ≤ r := min_le_left _ _
  have hl := mul_le_mul_of_nonneg_left (show 2*v ≤ 2*r by linarith)
    (zero_le_one.trans (q.crossing.gain_one (show 0 ≤ 2*p.b by linarith [q.band.sections.1])))
  refine ⟨v,⟨hv,by linarith [hr.left],by linarith [hr.negative],hl.trans_lt hr.wave,
    by linarith [hr.room],hv'.trans_lt hr.small,by linarith [hr.right]⟩,fun x hx => hs' ?_⟩
  rw [Metric.mem_ball,dist_eq_norm]
  exact hx.trans_lt ((show v ≤ s/2 from min_le_right _ _).trans_lt (half_lt_self hs))

structure Goes (n : ℕ) (e : ℝ) (Y : Path) (t u : ℝ) : Prop where
  path : Extended p n e 0 (horizon p e) (Y-meanPath p e)
  passage : PhysicalCrossing p n e q.d q.σ q.c q.r q.err Y t u
  after : stableEnd p q.σ e < t
  before : u < passageEnd p q.σ e
  stable : ∀ v ∈ Icc 0 (stableEnd p q.σ e), Attracting p e q.a q.L q.R v ((Y-meanPath p e) v)

theorem goes (hs : q.startRadius s) (he : q.Small e)
    (hy : Extended p n e 0 (horizon p e) (Y-meanPath p e))
    (hi : ‖Y 0-rootState p‖ ≤ s) : ∃ t u, q.Goes n e Y t u := by
  obtain ⟨⟨hn,h₀⟩,hw⟩ := q.crossing.near hs.1 hi
  have hneg := h₀.trans (neg_lt_zero.mpr hs.1.pos)
  obtain ⟨t,u,hp⟩ := q.crossing.crossing he.1 hy ⟨hn,hneg⟩
    (hw.trans (half_lt_self q.crossing.positive))
  have ht := q.band.times he.1.1 hp q.crossing.error he.2.2.2.1
  have hF : |residual p e (aMean ∘ Y) 0| < q.δ/2 := by
    rw [residual,Function.comp_apply,clock,mul_zero,sub_zero]
    exact hs.2 _ hi
  exact ⟨t,u,hy,hp,ht.1,ht.2,fun _ hv => q.band.centered he.1.1 hp hneg q.crossing.error
    q.error he.2.2.1 hF q.margin q.wave hv⟩

end TrackPlan

end FoldManifolds
