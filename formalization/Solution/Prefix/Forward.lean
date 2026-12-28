module
public import Solution.Prefix.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform forward convergence of the entire prefix evolution
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l n : ℕ} {b C K e τ : ℝ} {Z : Path} {Y : ℕ → Path} {v : X}

theorem CutDomain.forward_limit (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : τ ∈ stepInterval p e) {F : ℕ → Path}
    (hf : ∀ k, Extended p n e (past p e) (last p e) (F k))
    {z : E} (hl : Tendsto (fun k => F k τ) atTop (𝓝 z)) :
    ∃ H : Path, Extended p n e τ (last p e) H ∧ H τ = z ∧
      TendstoUniformlyOn F H atTop (Icc τ (last p e)) := by
  have hI : Icc τ (last p e) ⊆ stepInterval p e := Icc_subset_Icc ht.1 le_rfl
  have hz := fluc_of_limit hl (fun k => (hf k).fluc ht)
  obtain ⟨H,_,hH,hH',_⟩ := h.solve he ht.2 hI hz
  refine ⟨H,hH',hH,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro δ hδ
  let R := 1+(forceLip p l b C)^2
  have hr : 0 ≤ R := by unfold R; positivity
  have hc := ((hl.const_sub z).norm.pow 2).const_mul (Real.exp (R * (last p e - τ)))
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hc
  filter_upwards [hc.eventually (gt_mem_nhds (show 0 < δ^2 by positivity))] with k hk t ht'
  have hg := h.growth he hI (s := p.h) ⟨by linarith [h.order],le_rfl⟩
    hH' ((hf k).restrict ht.1 ht.2 le_rfl) ht'
  rw [obs_self,obs_self,hH] at hg
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hδ.le]
  exact lt_of_le_of_lt (hg.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht'.2 τ) hr))
    (sq_nonneg _))) hk

theorem CutDomain.forward_sum (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : τ ∈ stepInterval p e) (hz : Extended p n e (past p e) (last p e) Z)
    (hy : Increments p n e τ v Z Y) (hs : Summable (centered τ v Y)) :
    ∃ H : Path, Extended p n e τ (last p e) H ∧ H τ = atObservation τ v Z Y ∧
      TendstoUniformlyOn (partialPath Z Y) H atTop (Icc τ (last p e)) :=
  h.forward_limit he ht (hy.extended hz) (partialPath_tendsto hs Z)


end FoldManifolds
