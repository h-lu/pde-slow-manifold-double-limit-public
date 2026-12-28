module
public import Solution.Entry.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular entrance level and its exact extent on the stopped manifold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e K b C M R L t r δ d : ℝ} {k : Critical} {f : Frame}
  {S : Family} {g : W → W} {y z v w : W} {x : D} {a T c C₀ : ℝ}

namespace JetPlan
variable {H N E₀ : ℝ} (q : JetPlan p l n K b C M e H N E₀ S)
include q

theorem base_clock (hx : x ∈ wideSet p e) :
    bMean (FoldManifolds.base n (S.m e n).ψ x) = FoldManifolds.clock p e x.fst := by
  have hh := q.clock hx
  simp only [lift,bMean,WithLp.add_snd,lp.coeFn_add,Pi.add_apply,pt_snd,ext_zero_apply,
    add_zero] at hh
  exact hh

theorem entrance_regular (hx : x ∈ wideSet p e) :
    RegularLevel n (S.m e n).ψ x bMean := by
  have hp := q.chain.parameter.1
  have hd : HasFDerivAt (fun y : D => FoldManifolds.clock p e y.fst)
      (0 - e • timeCL) x :=
    (hasFDerivAt_const _ _).sub (timeCL.hasFDerivAt.const_smul e)
  have he : (bMean ∘ FoldManifolds.base n (S.m e n).ψ) =ᶠ[𝓝 x]
      fun y => FoldManifolds.clock p e y.fst := by
    filter_upwards [(wide_open p e).mem_nhds hx] with y hy
    exact q.base_clock hy
  refine ⟨par (-e⁻¹) 0,clip_zero _,?_⟩
  rw [he.fderiv_eq,hd.fderiv]
  change (0:ℝ) - e * (-e⁻¹) = 1
  simp [hp.ne']

theorem observed (hx : x ∈ cylinder n (horizon p e) (2*p.r)) :
    bMean ((S.m e n).ψ x) = FoldManifolds.clock p e x.fst ∧
    retained n ((S.m e n).ψ x) := by
  have hu : x ∈ jetDomain p e := jetDomain_mem q.force.order q.force.entry
    q.chain.parameter.1 ⟨hx.1,hx.2.2⟩
  have hh := q.base_retained hu.1
  rw [FoldManifolds.base,hx.2.1,show par x.fst x.snd = x from rfl] at hh
  exact ⟨by rw [← lift_active (S.m e n).ψ hx.2.1]; exact q.clock hu.1,hh⟩

theorem stopped_clock (ht : ∀ w ∈ ballN n p.r, (S.m e n).τ w ≤ horizon p e)
    (hx : x ∈ domain p n (S.m e n).τ) :
    bMean ((S.m e n).ψ x) = FoldManifolds.clock p e x.fst :=
  (q.observed ⟨⟨hx.2.1,hx.2.2.trans (ht _ hx.1)⟩,
    hx.1.1,by linarith [hx.1.2,norm_nonneg x.snd]⟩).1

end JetPlan

theorem entrance_level
    (hi : LabelInverse p.r (slowChange n f) f.inverse)
    (he : 0 < e) (ht : ∀ w ∈ ballN n p.r, 0 ≤ f.τ w)
    (hc : ∀ x ∈ domain p n f.τ, bMean (f.ψ x) = clock p e x.fst) :
    {y ∈ manifold p n f | bMean y = p.b} =
      (fun z => pt (Hgraph f z) (atBase p z)) '' entrySet p n f := by
  have hu (w : W) (hw : w ∈ ballN n p.r) : par 0 w ∈ domain p n f.τ :=
    ⟨hw,le_rfl,ht _ hw⟩
  have hm (w : W) (hw : w ∈ ballN n p.r) : bMean (f.ψ (par 0 w)) = p.b := by
    rw [hc _ (hu _ hw),clock,par_fst,mul_zero,sub_zero]
  have hy (w : W) (hw : w ∈ ballN n p.r) :
      pt (Hgraph f (zEntry f w)) (atBase p (zEntry f w)) = f.ψ (par 0 w) := by
    rw [Hgraph,EntranceBounds.on_ball hi hw,atBase,← hm _ hw]
    change pt _ (vOf ((f.ψ (par 0 w)).snd 0) (tail (f.ψ (par 0 w)).snd)) = _
    rw [vOf_decompose]
    rfl
  ext1 u
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hb⟩
    rw [hc x hx,clock] at hb
    have hx₀ : x.fst = 0 := (mul_eq_zero.mp (show e*x.fst = 0 by linarith)).resolve_left he.ne'
    refine ⟨zEntry f x.snd,⟨_,hx.1,rfl⟩,?_⟩
    dsimp only
    rw [hy x.snd hx.1,← hx₀]
    rfl
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    dsimp only
    rw [hy w hw]
    exact ⟨⟨_,hu _ hw,rfl⟩,hm _ hw⟩



theorem EntranceBounds.graph (h : EntranceBounds p n k f L)
    (hg : EntranceData p n k) (hs : RootStability p δ R)
    (hi : LabelInverse p.r (slowChange n f) f.inverse)
    (he : 0 < e) (ht : ∀ w ∈ ballN n p.r, 0 ≤ f.τ w)
    (hc : ∀ x ∈ domain p n f.τ, bMean (f.ψ x) = clock p e x.fst)
    (hj : 2*L ≤ C*e) (hG : graphFactor p R*L ≤ C*e)
    (hl : (1+rootLip p)*(4/3) ≤ C) : EntryGraph p n e C k f := by
  refine ⟨fun _ hz => h.covers hi hz,h.open_image hi,h.zero,entrance_level hi he ht hc,
    fun w hw => ⟨on_ball hi hw,(h.jets hw).trans hj,(h.slow_deriv hw.2).trans h.small⟩,
    fun z hz => ⟨(h.output hi hz).1,(h.output hi hz).2,h.smooth_inverse hi hz,
      h.smooth_graph hg hi hz,fun y hy => hi.lip _ ((h.image _).mp hz).1
        _ ((h.image _).mp hy).1⟩,fun z hz => ⟨(h.jet_graph hg hs hi hz).trans hG,
          fun y hy => (h.lip_graph hg hs hi (h.covers hi hz) (h.covers hi hy)).trans
            (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩⟩


end FoldManifolds
