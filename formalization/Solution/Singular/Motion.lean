module
public import Solution.Singular.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform reduced motion and strict increase away from the entrance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}
variable {w₀ w₁ : W} {k₀ : Critical} {δ₀ : ℝ}

structure RegularBranch (q : PreparedModel p) (n : ℕ) (a R : ℝ) (w₀ : W) (T : ℝ)
    (Z : Path) : Prop extends ReducedProfile q n w₀ T Z, ReducedMotion p n q.K q.b T Z where
  age : 0 < a
  band : 8*a < p.b/4
  radius : R ∈ Ioc 0 q.branch.Z₀
  weak : q.branch.verticalCost R ≤ 1/2
  label : ∀ s ∈ Icc 0 T, ‖labelPath Z s‖ < R
  speed : ∀ s ∈ Icc (2*a) T, ∀ t ∈ Icc (2*a) T, ‖labelPath Z t-labelPath Z s‖ ≤ |t-s|

theorem PreparedModel.regular_branches (q : PreparedModel p) (ha : 0 < a)
    (hband : 8*a < p.b/4) (hR : R ∈ Ioc 0 q.branch.Z₀) (hR' : q.branch.verticalCost R ≤ 1/2) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ n, ∀ w₀ ∈ ballN n r,
      RegularBranch q n a R w₀ ((q.κ n).T w₀) (incoming (q.κ n) w₀) := by
  obtain ⟨A,hA,hA',hA₀⟩ := ((show ∀ᶠ A in 𝓝[>] (0:ℝ), A ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT one_pos).and ((show ∀ᶠ A in 𝓝[>] (0:ℝ), A ≤ p.d from
    (eventually_le_nhds q.domain.scale).filter_mono nhdsWithin_le_nhds).and
    (((q.domain.speed_limit ha).eventually (eventually_le_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds))).exists
  have hu := (le_max_left _ _).trans_lt q.block.tests.sections.2.2.1
  obtain ⟨δ,hδ,hδ',hδ₀⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 R from
    Ioc_mem_nhdsGT hR.1).and ((tiny_mul (q.block.C+1) hA.1).and
      (tiny_mul q.branch.launchSlope (sub_pos.mpr hu)))).exists
  filter_upwards [Ioc_mem_nhdsGT q.series.radius,q.small_profile hδ.1] with r hr hw n w₀ hx
  have h := q.profile (n := n) (w₀ := w₀) ⟨hx.1,hx.2.trans_le hr.2⟩
  let Z := incoming (q.κ n) w₀
  let T := (q.κ n).T w₀
  have hl (s) (hs : s ∈ Icc 0 T) : ‖labelPath Z s‖ < δ := hw _ _ hx _ hs
  have hb (s) (hs : s ∈ Icc 0 T) : waveSize (Z s) ≤ A :=
    (h.wave hs).trans ((mul_le_mul_of_nonneg_left (hl _ hs).le
      (add_nonneg q.graph_nn one_pos.le)).trans hδ'.le)
  have hf (s) (hs : s ∈ Icc 0 T) : Z s ∈ fieldRegion q.K q.b 0 := by
    refine q.domain.point_region (by simpa using q.domain.entry.le) ?_
      ((h.center hs).trans (by linarith [q.domain.entry])) ((hb s hs).trans hA')
    refine abs_le.mpr ⟨?_,(h.below hs).trans (q.branch.fold_lt n
      (h.on_branch _ hs).2.1).le |>.trans ((le_max_right _ _).trans q.block.tests.sections.2.2.1.le)⟩
    rw [h.mean hs]
    refine le_trans ?_ (q.branch.left_lower (h.on_branch _ hs) ((abs_le.mp (h.center hs)).2))
    have hi := mul_le_mul_of_nonneg_left (hl _ hs).le q.branch.launchSlope_pos.le
    unfold labelPath at hi
    linarith only [hi,hδ₀,neg_le_abs (ub p)]
  have hj := h.reduced.motion q.domain.entry hf (fun _ hs => h.elliptic hs)
  have hd := q.domain.aged_reduced ha hA.2 h.reduced hf hb (fun _ _ => rfl)
    (fun _ hs => h.elliptic hs)
  refine ⟨h,hj,ha,hband,hR,hR',fun _ hs => (hl _ hs).trans_le hδ.2,?_⟩
  intro s hs t ht
  have hi := hd.wave_abs q.domain (s := s) (t := t) (by rwa [div_one]) (by rwa [div_one])
  rw [one_mul] at hi
  rw [labelPath_diff]
  exact hi.trans (mul_le_of_le_one_right (abs_nonneg _) hA₀)

namespace RegularBranch
variable (m₀ : RegularBranch q n a R w₀ T Z)
include m₀

theorem last : 8*a < T := by linarith [m₀.band,m₀.times.1,m₀.age]

theorem later (hs : s ∈ Icc (2*a) T) : s ∈ Icc 0 T :=
  Icc_subset_Icc_left (by linarith [m₀.age]) hs

theorem strictly : StrictMonoOn (aMean ∘ Z) (Icc (2*a) T) := by
  intro s hs t ht hst
  by_contra! hle
  have hs₀ := m₀.later hs
  have ht₀ := m₀.later ht
  have hh := q.branch.clipped_compare n (m₀.inside hs₀) (m₀.inside ht₀) hle m₀.radius.2
    (m₀.label _ hs₀) (m₀.label _ ht₀)
  rw [m₀.exact_clock hs₀,m₀.exact_clock ht₀,norm_sub_rev] at hh
  have hi := hh.trans (mul_le_mul m₀.weak (m₀.speed _ hs _ ht)
    (norm_nonneg _) (by norm_num))
  rw [abs_of_pos (sub_pos.mpr hst)] at hi
  linarith

theorem slow_lip (hs : s ∈ Icc (2*a) T) (ht : t ∈ Icc (2*a) T) :
    ‖(Z t).snd-(Z s).snd‖ ≤ 2*|t-s| := by
  have hi := split_norm ((Z t).snd-(Z s).snd)
  have hv := m₀.clock _ (m₀.later ht)
  have hu := m₀.clock _ (m₀.later hs)
  rw [bMean] at hv hu
  rw [lp.coeFn_sub,Pi.sub_apply,hv,hu,sub_sub_sub_cancel_left,abs_sub_comm,Q_sub] at hi
  have hh := m₀.speed _ hs _ ht
  rw [labelPath_diff,wavePath,wavePath] at hh
  linarith only [hi,hh]

end RegularBranch

end FoldManifolds

