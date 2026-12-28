module
public import Solution.Damping.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint comparison for scalar paths with derivative control only in the interior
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

theorem First.no_decrease (hf : First f τ t a) (hc : ContinuousOn f (Icc τ t)) (ht : τ < t)
    (hd : ∀ᶠ s in 𝓝[<] t, ∃ v, HasDerivAt f v s ∧ v < 0) : False := by
  obtain ⟨u,hu,hg⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hd
  let z := max τ u
  have hz : z < t := max_lt ht hu
  have h₀ : τ ≤ z := le_max_left _ _
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hz
    (hc.mono (Icc_subset_Icc_left h₀)) (fun _ hs => by
      obtain ⟨v,hv,_⟩ := hg ⟨(le_max_right _ _).trans hs.1.le,hs.2⟩
      exact hv.deriv.symm ▸ hv)
  obtain ⟨v,hv,hn⟩ := hg ⟨(le_max_right _ _).trans hw.1.le,hw.2⟩
  rw [hv.deriv,hf.2.1] at he
  exact hn.not_ge (he.symm ▸ (div_pos (sub_pos.mpr (hf.2.2 z ⟨h₀,hz⟩)) (sub_pos.mpr hz)).le)

theorem strict_barrier (hc : ContinuousOn f (Icc τ u)) (h₀ : f τ < a)
    (hd : ∀ t ∈ Ioc τ u, f t = a → ∀ᶠ s in 𝓝[<] t, ∃ v, HasDerivAt f v s ∧ v < 0) :
    ∀ t ∈ Icc τ u, f t < a := by
  intro t ht
  by_contra! h
  obtain ⟨z,hz,hf⟩ := exists_first (hc.mono (Icc_subset_Icc_right ht.2)) h₀ h ht.1
  have hi := hz.2.trans ht.2
  exact hf.no_decrease (hc.mono (Icc_subset_Icc_right hi)) hz.1 (hd z ⟨hz.1,hi⟩ hf.2.1)

namespace ScalarTrace
variable (q : ScalarTrace p e u d δ f)
include q

theorem left_ode (ht : t ∈ Ioc 0 u) (hs : ContDiffAt ℝ ∞ p.R.f (f t,clock p e t,0))
    (hr : δ < R) :
    ∀ᶠ s in 𝓝[<] t, ∃ v, HasDerivAt f v s ∧ |v - p.R.f (f t,clock p e t,0)| < R := by
  have hh : Icc 0 u ∈ 𝓝[<] t := mem_of_superset (Ioc_mem_nhdsLT ht.1)
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have h₁ : Tendsto (fun s => (f s,clock p e s,(0:ℝ))) (𝓝[<] t) (𝓝 (f t,clock p e t,0)) :=
    ((q.cont t (Ioc_subset_Icc_self ht)).tendsto.mono_left (nhdsWithin_le_of_mem hh)).prodMk_nhds
      (((show Continuous (clock p e) by unfold clock; fun_prop).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  have h₂ := (Metric.tendsto_nhds.mp (hs.continuousAt.tendsto.comp h₁)) (R-δ) (by linarith)
  filter_upwards [Ioo_mem_nhdsLT ht.1,h₂] with s hs' h₃
  obtain ⟨v,hv,hv'⟩ := q.ode s ⟨hs'.1,hs'.2.trans_le ht.2⟩
  refine ⟨v,hv,(abs_sub_le _ (p.R.f (f s,clock p e s,0)) _).trans_lt ?_⟩
  rw [Real.dist_eq,Function.comp_apply] at h₃
  linarith

theorem upper (ht : t ∈ Icc 0 u) (h₀ : f 0 < a)
    (hd : ∀ s ∈ Icc 0 t, ContDiffAt ℝ ∞ p.R.f (a,clock p e s,0) ∧
      p.R.f (a,clock p e s,0) < -δ) : f t < a := by
  refine strict_barrier (q.cont.mono (Icc_subset_Icc_right ht.2)) h₀ ?_ t (right_mem_Icc.mpr ht.1)
  intro s hs he
  obtain ⟨hc,hr⟩ := hd s (Ioc_subset_Icc_self hs)
  rw [← he] at hc hr
  filter_upwards [q.left_ode ⟨hs.1,hs.2.trans ht.2⟩ hc
    (show δ < -p.R.f (f s,clock p e s,0) by linarith)] with z hz
  obtain ⟨v,hv,hv'⟩ := hz
  exact ⟨_,hv,by linarith [(abs_lt.mp hv').2]⟩

theorem lower (ht : t ∈ Icc 0 u) (h₀ : a < f 0)
    (hd : ∀ s ∈ Icc 0 t, ContDiffAt ℝ ∞ p.R.f (a,clock p e s,0) ∧
      δ < p.R.f (a,clock p e s,0)) : a < f t := by
  have hi : -f 0 < -a := neg_lt_neg h₀
  refine neg_lt_neg_iff.mp (strict_barrier (q.cont.neg.mono (Icc_subset_Icc_right ht.2))
    hi ?_ t (right_mem_Icc.mpr ht.1))
  intro s hs he
  obtain ⟨hc,hr⟩ := hd s (Ioc_subset_Icc_self hs)
  have he' : f s = a := neg_injective he
  rw [← he'] at hc hr
  filter_upwards [q.left_ode ⟨hs.1,hs.2.trans ht.2⟩ hc hr] with z hz
  obtain ⟨v,hv,hv'⟩ := hz
  exact ⟨_,hv.neg,by linarith [(abs_lt.mp hv').1]⟩

end ScalarTrace

end FoldManifolds

