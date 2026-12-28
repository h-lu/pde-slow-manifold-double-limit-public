module
public import Solution.Duration.Uniform
public import Solution.Tangent.Hits
public import Solution.Fold.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local smoothness of first hitting times without a global monotonicity assumption
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {F : W × ℝ → ℝ} {w : W} {t T α : ℝ}

theorem First.hit_eq {f : ℝ → ℝ} (h : First f 0 t α) :
    hitTime f α = t :=
  (show First f 0 (hitTime f α) α from Classical.epsilon_spec
    (show ∃ s, First f 0 s α from ⟨t,h⟩)).unique h

theorem First.stable_root (h : First (fun s => F (w,s)) 0 t α)
    (ht : 0 < t) (hc : ∀ s ∈ Icc 0 t, ContinuousAt F (w,s))
    {g : W → ℝ} (hg : ContinuousAt g w) (he : g w = t)
    (hu : ∀ᶠ q in 𝓝 (w,t), F q = F (w,t) ↔ g q.1 = q.2) :
    ∀ᶠ v in 𝓝 w, ∀ s ∈ Icc 0 (g v), F (v,s) = α → g v = s := by
  have hi : ∀ᶠ v in 𝓝 w, ∀ r ∈ Icc (0:ℝ) 1,
      F (v,r*g v) = α → g v = r*g v := by
    refine compact_prod_eventually isCompact_Icc ?_
    intro r hr
    let φ := 𝓝 w ×ˢ 𝓝[Icc (0:ℝ) 1] r
    have hz : Tendsto (fun z : W × ℝ => (z.1,z.2*g z.1)) φ (𝓝 (w,r*t)) := by
      rw [← he]
      exact tendsto_fst.prodMk_nhds
        ((tendsto_snd.mono_right nhdsWithin_le_nhds).mul (hg.tendsto.comp tendsto_fst))
    by_cases ha : r = 1
    · rw [ha,one_mul] at hz
      filter_upwards [hz.eventually hu] with z hh
      intro hz'
      exact hh.mp (hz'.trans h.2.1.symm)
    have hb : r*t ∈ Ico 0 t := ⟨mul_nonneg hr.1 ht.le,
      mul_lt_of_lt_one_left ht (lt_of_le_of_ne hr.2 ha)⟩
    have hd : F (w,r*t) < α := h.2.2 _ hb
    filter_upwards [((hc _ (Ico_subset_Icc_self hb)).tendsto.comp hz).eventually
      (gt_mem_nhds hd)] with z hh
    exact fun hz' => False.elim ((ne_of_lt hh) hz')
  filter_upwards [hi,hg.eventually (lt_mem_nhds (by rwa [he] : 0 < g w))] with v hv hp s hs
  have hp' : 0 < g v := hp
  have hh := hv (s/g v) ⟨div_nonneg hs.1 hp'.le,(div_le_one hp').mpr hs.2⟩
  rwa [div_mul_cancel₀ _ hp'.ne'] at hh

theorem First.smooth_time (h : First (fun s => F (w,s)) 0 t α)
    (ht : t ∈ Ioo 0 T)
    (hc : ∀ s ∈ Icc 0 t, ContinuousAt F (w,s))
    (hu : ∀ᶠ v in 𝓝 w, ContinuousOn (fun s => F (v,s)) (Icc 0 T))
    (hf : ContDiffAt ℝ 1 F (w,t))
    (hs : deriv (fun s => F (w,s)) t ≠ 0) :
    ContDiffAt ℝ 1 (fun v => hitTime (fun s => F (v,s)) α) w := by
  have hd := ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp
    t (hasFDerivAt_prodMk_right w t)).hasDerivAt
  have hm : (fderiv ℝ F (w,t) ∘L ContinuousLinearMap.inr ℝ W ℝ).IsInvertible :=
    real_map_invertible _ (hd.deriv ▸ hs)
  let g := hf.implicitFunction one_ne_zero hm
  have hg : ContDiffAt ℝ 1 g w := hf.contDiffAt_implicitFunction one_ne_zero hm
  have he : g w = t := hf.implicitFunction_apply_self one_ne_zero hm
  have hb := h.stable_root ht.1 hc hg.continuousAt he
    (hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hm)
  have hi : ∀ᶠ v in 𝓝 w, g v ∈ Ioo 0 T :=
    hg.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rwa [he]))
  have h₀ : ∀ᶠ v in 𝓝 w, F (v,0) < α :=
    ((hc 0 (left_mem_Icc.mpr ht.1.le)).tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      (gt_mem_nhds (h.2.2 0 ⟨le_rfl,ht.1⟩))
  have ha : ∀ᶠ v in 𝓝 w, F (v,g v) = F (w,t) :=
    hf.eventually_apply_implicitFunction one_ne_zero hm
  apply hg.congr_of_eventuallyEq
  filter_upwards [hb,hi,h₀,ha,hu] with v hv hp h₁ h₂ hh
  obtain ⟨s,hss,hf'⟩ := exists_first (hh.mono (Icc_subset_Icc_right hp.2.le)) h₁
    (h₂.trans h.2.1).ge hp.1.le
  exact hf'.hit_eq.trans (hv _ (Ioc_subset_Icc_self hss) hf'.2.1).symm


end FoldManifolds

