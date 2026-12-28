module
public import Solution.Dynamics.CutBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness for arbitrary extended trajectories and uniform bounds in a cut domain
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n m : ℕ} {e l t u K b C s : ℝ} {Y Z : Path} {x H : E}

theorem extendedRhs.source (h : extendedRhs p n e t x H) :
    FoldManifolds.source p n e (cutPoint p e t x) (H + pt 0 (flat (-e))) := by
  refine ⟨h.1,fun j => ?_⟩
  obtain ⟨hf,hg⟩ := h.2 j
  simp only [WithLp.add_fst,WithLp.add_snd,pt_fst,pt_snd,add_zero,lp.coeFn_add,
    Pi.add_apply,flat_apply,hf,hg]
  by_cases hj : j = 0 <;> simp [hj,slow]

theorem Extended.continuous (h : Extended p n e l u Y) : ContinuousOn Y (Icc l u) := by
  obtain ⟨_,hF,_⟩ := h; exact hF.2.1

theorem Extended.fluc (h : Extended p n e l u Y) (ht : t ∈ Icc l u) :
    FoldManifolds.fluc n (Y t) := by
  obtain ⟨_,_,hF⟩ := h; exact (hF _ ht).1

def cutPath (p : Data) (e : ℝ) (Y : Path) : Path := fun t => cutPoint p e t (Y t)

theorem Extended.smooth (h : Extended p n e l u Y) :
    ∀ v ∈ swept p e l u (cutPath p e Y), ContDiffAt ℝ ∞ p.R.f v ∧ ContDiffAt ℝ ∞ p.R.g v := by
  obtain ⟨_,_,hr⟩ := h
  rintro _ ⟨⟨t,s⟩,⟨ht,hs⟩,rfl⟩
  exact (hr t ht).2.1.2.2.2 s hs

theorem Extended.compact (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ) (hd : 0 < p.d)
    (h : Extended p n e l u Y) : IsCompact (swept p e l u (cutPath p e Y)) := by
  have hy : ContinuousOn (cutPath p e Y) (Icc l u) :=
    (cutPoint_continuous hχ hd e).comp_continuousOn (f := fun t => (t,Y t))
      (continuousOn_id.prodMk h.continuous)
  have hc := (values_continuous hh hL e).comp_continuousOn
    (hy.prodMap (continuousOn_id (s := spatial p)))
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hc

theorem Extended.unique (hh : 1/2 < p.h) (hL : 0 < p.L) (hχ : Cutoff p.χ) (hd : 0 < p.d)
    (he : 0 ≤ e) (h : Extended p n e l u Y) (h' : Extended p n e l u Z) (hi : Y l = Z l) :
    EqOn Y Z (Icc l u) := by
  let V := swept p e l u (cutPath p e Y) ∪ swept p e l u (cutPath p e Z)
  have hc := (h.compact hh hL hχ hd).union (h'.compact hh hL hχ hd)
  have hs : ∀ v ∈ V, ContDiffAt ℝ ∞ p.R.f v ∧ ContDiffAt ℝ ∞ p.R.g v :=
    fun _ hv => hv.elim (h.smooth _) (h'.smooth _)
  obtain ⟨K,hK⟩ := scalar_lipschitz_compact hc fun x hx => (hs x hx).1
  obtain ⟨K',hK'⟩ := scalar_lipschitz_compact hc fun x hx => (hs x hx).2
  obtain ⟨F,hF,hy⟩ := h
  obtain ⟨G,hG,hz⟩ := h'
  let k := (K:ℝ)^2 + e^2*(K':ℝ)^2
  have hk : 0 ≤ k := by unfold k; positivity
  have h₀ : 0 ≤ p.h := by linarith
  have hv := (hF.difference hG).observed h₀
  intro t ht
  have hu := hv.growth he (mul_nonneg hk (sq_nonneg (cutConstant p.χ))) (fun r hr => by
    have H := (hy r hr).2.source.lipschitz hh hL (hz r hr).2.source hK hK'
      (fun s h => .inl (swept_mem p e (cutPath p e Y) hr h))
      (fun s h => .inr (swept_mem p e (cutPath p e Z) hr h))
    rw [add_sub_add_right_eq_sub] at H
    rw [mul_assoc]
    refine H.trans (mul_le_mul_of_nonneg_left ?_ hk)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (cutPoint_lipschitz hχ hd h₀ e r _ _) 2) ht
  simp only [Function.comp_apply,Pi.sub_apply,obs_sub p h₀] at hu
  rw [hi,sub_self,norm_zero,
    zero_pow (by decide : 2 ≠ 0),mul_zero] at hu
  apply obs_injective h₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (by simpa using hu) le_rfl) (norm_nonneg _)))

theorem CutDomain.growth (h : CutDomain p m K b C) (he : e ∈ Ioc 0 p.b)
    (hI : Icc l u ⊆ Icc (past p e) (last p e)) (hs : s ∈ Icc (-p.h) p.h)
    (hy : Extended p n e l u Y) (hz : Extended p n e l u Z) (ht : t ∈ Icc l u) :
    ‖obs p s (Y t - Z t)‖^2 ≤
      Real.exp ((1+(forceLip p m b C)^2)*(t-l))*‖obs p s (Y l - Z l)‖^2 := by
  obtain ⟨F,hF,hY⟩ := hy
  obtain ⟨G,hG,hZ⟩ := hz
  refine ((hF.difference hG).observed hs.2).growth he.1.le (sq_nonneg _) (fun r hr => ?_) ht
  simp only [Function.comp_apply,Pi.sub_apply,(hY r hr).2.eq,(hZ r hr).2.eq]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.lipschitz he (hI hr) hs _ _ _) _


end FoldManifolds
