module
public import Solution.Germ.Kernel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Lipschitz estimate on all nearby secants in the germ
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → E} {A : V →L[ℝ] E} {L : X →L[ℝ] E} {k : Critical}
  {e t K R D₀ : ℝ} {x y : E} {M : Set E} {S : Family} {w z : W}

theorem reconstruct_secant (hL : ∀ v : V, A v = L (A v).snd)
    (hD : 0 ≤ D₀) (hs : (1+‖L‖)*K*D₀ ≤ 1/2)
    {a : V} {x : E} (ha : ‖a‖ ≤ K*‖A a‖) (hx : ‖x-A a‖ ≤ D₀*‖a‖) :
    ‖x‖ ≤ 3*‖L‖*‖x.snd‖ := by
  have hm : ‖A a‖ ≤ ‖L‖*‖(A a).snd‖ := (congrArg norm (hL a)).le.trans (L.le_opNorm _)
  have hv : ‖(A a).snd‖ ≤ ‖x-A a‖+‖x.snd‖ := by
    apply (norm_le_norm_sub_add _ _).trans
    rw [norm_sub_rev]
    exact add_le_add_left (WithLp.norm_snd_le _ (x-A a)) _
  have hi := hx.trans (mul_le_mul_of_nonneg_left ha hD)
  have hn : (1+‖L‖)*‖x-A a‖ ≤ 1/2*‖A a‖ := by
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1+‖L‖)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hs (norm_nonneg (A a))]
  have hh := hm.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L))
  linarith only [hn,hh,norm_nonneg (x-A a),norm_le_norm_sub_add x (A a),mul_nonneg (norm_nonneg L)
    (norm_nonneg (x-A a))]

theorem strict_secant [CompleteSpace V] (hf : HasStrictFDerivAt f A 0)
    (hi : Function.Injective A) (hc : IsClosed (Set.range A))
    (hL : ∀ v : V, A v = L (A v).snd) :
    ∃ B ∈ 𝓝 (0:V), ∀ x ∈ B, ∀ y ∈ B, ‖f x-f y‖ ≤ 3*‖L‖*‖(f x-f y).snd‖ := by
  obtain ⟨K,hK⟩ := A.antilipschitz_of_injective_of_isClosed_range hi hc
  obtain ⟨d,hd,hs⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (tiny_mul ((1+‖L‖)*K) (by norm_num : (0:ℝ) < 1/2))).exists
  obtain ⟨B,hB,hb⟩ := hf.approximates_deriv_on_nhds (c := ⟨d,hd.le⟩) (Or.inr hd)
  refine ⟨B,hB,fun x hx y hy => reconstruct_secant hL hd.le hs.le ?_
    (hb x hx y hy)⟩
  simpa only [dist_zero_right,map_zero] using! hK.le_mul_dist (x-y) 0

omit [NormedSpace ℝ V] in
theorem inside_germ {U : Set V} (hu : (0:V) ∈ U) (hi : IsEmbedding (U.domRestrict f))
    {B : Set V} (hb : B ∈ 𝓝 (0:V)) :
    ∃ D ∈ 𝓝 (f 0), ∀ w ∈ U, f w ∈ D → w ∈ B := by
  have ha : (Subtype.val : U → V) ⁻¹' B ∈ 𝓝 (⟨0,hu⟩ : U) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hb
  rw [hi.toIsInducing.nhds_eq_comap] at ha
  obtain ⟨D,hD,h₀⟩ := mem_comap.mp ha
  exact ⟨D,hD,fun w hw hv => h₀ (show (⟨w,hw⟩ : U) ∈ U.domRestrict f ⁻¹' D from hv)⟩

def trueGraph (p : Data) (k : Critical) (e : ℝ) (x : X) :=
  pt (U k x + flat (ai p e-ub p)) x

theorem trueGraph_diff (h : ContDiffAt ℝ 1 (U k) (atBase p 0)) (e : ℝ) :
    DifferentiableAt ℝ (trueGraph p k e) (translated p k e 0).snd :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.differentiableAt.comp _
    (((h.differentiableAt one_ne_zero).add_const _).prodMk differentiableAt_id)

def SlowGraph (M : Set E) (x : E) :=
  ∃ K > 0, ∃ O ∈ 𝓝 x, ∀ y ∈ M ∩ O, ∀ z ∈ M ∩ O, ‖y-z‖ ≤ K*‖(y-z).snd‖

theorem EntranceGerm.slow_graph (hg : EntranceGerm p k e M)
    (hk : ContDiffAt ℝ 1 (U k) (atBase p 0)) :
    SlowGraph M (translated p k e 0) := by
  obtain ⟨V,hV,f,U,O,h₀,ho,hu,hO,hy,hm,hi,hd,⟨u,hs⟩,he⟩ := hg
  let : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨hh,ha,hb⟩ := hd 0 hu
  have hf := (hh.differentiableAt one_ne_zero).hasFDerivAt
  have hv : bMeanCL (fderiv ℝ f 0 u) = 1 := by
    change fderiv ℝ (⇑bMeanCL ∘ f) 0 u = 1 at hs
    rw [(bMeanCL.hasFDerivAt.comp 0 hf).fderiv] at hs
    exact hs
  have hj : DifferentiableAt ℝ (trueGraph p k e) (f 0).snd := by
    rw [h₀]; exact trueGraph_diff hk e
  obtain ⟨L,hL⟩ := submersion_reconstruction hh hf hj.hasFDerivAt hv (by
    filter_upwards [ho.mem_nhds hu,hf.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (h₀.symm ▸ hy))] with v hv hv' hmean
    have hi : bMean (f v) = p.b := hmean.trans (by rw [h₀]; exact vOf_zero_apply _ _)
    obtain ⟨h₁,h₂⟩ := he _ hv' hi
    obtain ⟨w,_,hw⟩ := h₂.mp (h₁.mp ⟨v,hv,rfl⟩)
    rw [← hw]; rfl)
  obtain ⟨B,hB,hb'⟩ := strict_secant (hh.hasStrictFDerivAt hf one_ne_zero) ha hb.isClosed hL
  obtain ⟨D,hD,hd'⟩ := inside_germ hu hi hB
  rw [h₀] at hD
  refine ⟨1+3*‖L‖,by positivity,O ∩ D,inter_mem (hO.mem_nhds hy) hD,?_⟩
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := hm ⟨hx.1,hx.2.1⟩
  obtain ⟨w,hw,rfl⟩ := hm ⟨hy.1,hy.2.1⟩
  exact (hb' v (hd' _ hv hx.2.2) w (hd' _ hw hy.2.2)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

end FoldManifolds
