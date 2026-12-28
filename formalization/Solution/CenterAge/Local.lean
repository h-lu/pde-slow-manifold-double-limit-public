module
public import Solution.CenterAge.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One positive age surplus for all retained ranks on the localized set
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {k : Critical} {d : Bounds} {Y a b α t T R η δ C e : ℝ} {z w : W}
  {n m : ℕ} {S : Family}

theorem SectionCore.localized_delay (g : SectionCore p C S) (hf : FlatPair p.R)
    (hh : 1/2 < p.h) (hπ : p.L = Real.pi) (hb : 0 < p.b)
    (hR : 0 < R) :
    ∃ α ∈ Ioc 0 (R/4), ∃ η ∈ Ioc 0 (R/8), ∃ δ > 0,
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ m, MiddleCut p e m → ∀ n, ∀ w ∈ ballN n p.r,
      ‖w‖ ≤ R → ‖P m (ext w)-ext (α • axis 0)‖ ≤ 2*η → p.b+δ ≤ (S.crit n).T w := by
  obtain ⟨d,Y,_,_,hs⟩ := g.2.2.2.2.2
  have hw := firstWeight_pos p
  have hd := foldCost_pos p d (hs pde).1.2.1
  let α := min (min (R/4) (1/2)) (firstWeight p/20/foldCost p d)
  have hα : 0 < α := by unfold α; positivity
  have h₁ : α ≤ min (R/4) (1/2) := min_le_left _ _
  have h₂ : α ≤ firstWeight p/20/foldCost p d := min_le_right _ _
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  let f := Real.exp (-(2*p.b))*α
  have h₀ : 0 < f := mul_pos (Real.exp_pos _) hα
  let η := min (R/8) (f/64)
  have hη : 0 < η := by unfold η; positivity
  have hδ := sq_pos_of_pos (mul_pos hw h₀)
  refine ⟨α,⟨hα,h₃⟩,η,⟨hη,min_le_left _ _⟩,(firstWeight p*f)^2/10,by positivity,?_⟩
  have hp : 0 < A₀ := by norm_num [A₀]
  filter_upwards [Ioc_mem_nhdsGT (show 0 < η*(A₀*(p.b/2))/R by positivity)]
    with e he m hm n w hw' hwr hwa
  have h := ((hs n).2 w hw').1
  let T := (S.crit n).T w
  have hT : 0 < T := (half_pos hb).trans h.1
  let t := Real.exp (-T)*α
  have ht : f ≤ t := mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg h.2.1.le)) hα.le
  have hu : t ≤ α := mul_le_of_le_one_left hα.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT.le))
  have hc := h.in_branch (right_mem_Icc.mpr hT.le)
  have hz := hc.1.tail hc.2
  have h₅ : Real.exp (-μ p m*T)*‖w‖ ≤ η :=
    hm.tail_heat he.1 hb h.1.le hη ((mul_le_mul_of_nonneg_left hwr he.1.le).trans
      ((le_div_iff₀ hR).mp he.2))
  have h₆ : ‖tail (contact (S.crit n) w) - t • axis 0‖ ≤ t/16 := by
    refine (h.contact_distance hf hb hπ m α).trans ?_
    change _ + Real.exp (-μ p m*T)*‖w‖ ≤ _
    linarith only [hwa,h₅,show η ≤ f/64 from min_le_right _ _,ht,h₀]
  have h₇ : foldCost p d*t ≤ firstWeight p/20 :=
    (mul_le_mul_of_nonneg_left hu hd.le).trans ((le_div_iff₀' hd).mp h₂)
  have h₈ := (hs n).1.cone_delay hh hπ hf.1 hz (h₀.trans_le ht) (hu.trans h₄) h₇ h₆
  have h₉ := (h.contact_identity hb).trans_le h₈
  linarith only [h₉,pow_le_pow_left₀ (mul_pos hw h₀).le (mul_le_mul_of_nonneg_left ht hw.le) 2]

end FoldManifolds
