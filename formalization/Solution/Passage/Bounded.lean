module
public import Solution.Passage.Barrier
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A bounded continuation of the scalar equation and a uniform existence interval
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V c e η t : ℝ} {B : ℝ → ℝ}

def scalarBlock (A V η : ℝ) : Set BoxPoint := Icc (-A) A ×ˢ Icc (-V) V ×ˢ Icc (-η) η

def truncateAt (A a : ℝ) := min (max a (-A)) A

theorem truncateAt_mem (hA : 0 < A) (a : ℝ) : truncateAt A a ∈ Icc (-A) A :=
  ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

theorem truncateAt_lipschitz (A : ℝ) : LipschitzWith 1 (truncateAt A) :=
  (LipschitzWith.id.max_const _).min_const _

theorem truncateAt_eq {a : ℝ} (ha : a ∈ Icc (-A) A) : truncateAt A a = a := by
  rw [truncateAt,max_eq_left ha.1,min_eq_left ha.2]

def blockForce (p : Data) (A V e t a : ℝ) :=
  p.R.f (truncateAt A a,truncateAt V (clock p e t),e)

structure ScalarControl (p : Data) (A V c η : ℝ) (L K : NNReal) : Prop where
  sections : Sections p
  upper : max |ub p| p.ρ < A
  vertical : p.b < V
  small : 0 < η
  slope : c ∈ Ioo 0 (baseSlope p)
  test : ∀ e ∈ Icc (-η) η, velocityBox p A V c e
  lipschitz : LipschitzOnWith K p.R.f (scalarBlock A V η)
  size : ∀ x ∈ scalarBlock A V η, ‖p.R.f x‖ ≤ L

theorem ScalarSections.control (h : ScalarSections p A V B) (hR : Admissible p.R) :
    ∃ c η L K, ScalarControl p A V c η L K := by
  obtain ⟨δ,hδ,hv⟩ := h.velocity hR
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff.mp hv
  have ht (e : ℝ) (he : e ∈ Icc (-(η/2)) (η/2)) : velocityBox p A V δ e :=
    hη' (by rw [Real.dist_eq,sub_zero]; exact (abs_le.mpr he).trans_lt (by linarith))
  have hb : IsCompact (scalarBlock A V (η/2)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc (x : BoxPoint) (hx : x ∈ scalarBlock A V (η/2)) : ContDiffAt ℝ 1 p.R.f x :=
    (ht x.2.2 hx.2.2 x.1 hx.1 x.2.1 hx.2.1).1
  have hl : LocallyLipschitzOn (scalarBlock A V (η/2)) p.R.f := by
    intro x hx
    obtain ⟨K,U,hU,hL⟩ := (hc x hx).exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hb
  obtain ⟨L,hL⟩ := hb.exists_bound_of_continuousOn hK.continuousOn
  exact ⟨δ,η/2,Real.toNNReal L,K,h.sections,h.upper,h.vertical,by positivity,hδ,ht,hK,
    fun x hx => (hL x hx).trans (Real.le_coe_toNNReal _)⟩

namespace ScalarControl
variable {L K : NNReal} (h : ScalarControl p A V c η L K)
include h

theorem hpos : 0 < A := h.sections.2.1.trans ((le_max_right _ _).trans_lt h.upper)
theorem vpos : 0 < V := h.sections.1.trans h.vertical

theorem point (he : e ∈ Icc (-η) η) (t a : ℝ) :
    (truncateAt A a,truncateAt V (clock p e t),e) ∈ scalarBlock A V η :=
  ⟨truncateAt_mem h.hpos a,truncateAt_mem h.vpos _,he⟩

theorem lip (he : e ∈ Icc (-η) η) (t : ℝ) : LipschitzWith K (blockForce p A V e t) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  refine (h.lipschitz.dist_le_mul _ (h.point he t a) _ (h.point he t b)).trans
    (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simpa only [Prod.dist_eq,dist_self,max_self,max_eq_left dist_nonneg,
    NNReal.coe_one,one_mul] using (truncateAt_lipschitz A).dist_le_mul a b

theorem continuous (he : e ∈ Icc (-η) η) (a : ℝ) : Continuous (fun t => blockForce p A V e t a) :=
  h.lipschitz.continuousOn.comp_continuous
    (continuous_const.prodMk (((truncateAt_lipschitz V).continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id'))).prodMk continuous_const))
    fun t => h.point he t a

theorem solve (he : e ∈ Icc (-η) η) {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u) (a₀ : ℝ) :
    ∃ y : ℝ → ℝ, y 0 = a₀ ∧ ∀ t ∈ Icc l u, HasDerivAt y (blockForce p A V e t (y t)) t := by
  let t₀ : Icc (l-1) (u+1) := ⟨0,by constructor <;> linarith⟩
  let r := Real.toNNReal (L*max (u+1-0) (0-(l-1)))
  have hf : IsPicardLindelof (blockForce p A V e) t₀ a₀ r 0 L K :=
    ⟨fun t _ => (h.lip he t).lipschitzOnWith,fun x _ => (h.continuous he x).continuousOn,
      fun t _ x _ => h.size _ (h.point he t x),by
        rw [NNReal.coe_zero,sub_zero (r:ℝ)]; exact Real.le_coe_toNNReal _⟩
  obtain ⟨y,hy,hf'⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨y,hy,fun t ht => ?_⟩
  have ht' : t ∈ Ioo (l-1) (u+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (hf' t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

end ScalarControl


end FoldManifolds
