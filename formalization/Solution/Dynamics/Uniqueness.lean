module
public import Solution.Dynamics.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness for all mild solutions in the frozen definition
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {s e l u t : ℝ} {Y Z : Path}

theorem lower_injective (hs : s ≤ p.h) : Function.Injective (lower p s) := by
  intro x y h
  apply eq_of_coords
  intro j
  have he := congrArg (fun z : X => z j) h
  simp only [lower_coord p hs] at he
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos (q_pos _ _) _).ne' he

theorem obs_injective (hs : s ≤ p.h) : Function.Injective (obs p s) := by
  intro x y h
  exact pt_ext (lower_injective hs (congrArg WithLp.fst h))
    (lower_injective hs (congrArg WithLp.snd h))

variable (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 ≤ e)
include hh hL he

theorem Mild.continuous_dependence (h : Mild p n e l u Y) (h' : Mild p n e l u Z) :
    ∃ C > 0, ∀ t ∈ Icc l u,
      ‖obs p 0 (Y t - Z t)‖^2 ≤ Real.exp (C*(t-l))*‖obs p 0 (Y l - Z l)‖^2 := by
  obtain ⟨K,K',hf,hg⟩ := h.swept_lipschitz hh hL h'
  obtain ⟨F,hF,hy⟩ := h
  obtain ⟨G,hG,hz⟩ := h'
  let k := (K:ℝ)^2 + e^2*(K':ℝ)^2
  have hk : 0 ≤ k := by unfold k; positivity
  have hv := (hF.difference hG).observed (s := 0) (by linarith)
  refine ⟨1+k,by positivity,fun _ ht => hv.growth he hk ?_ ht⟩
  intro t ht
  exact (hy t ht).lipschitz hh hL (hz t ht) hf hg
    (fun s hs => .inl (swept_mem p e Y ht hs)) (fun s hs => .inr (swept_mem p e Z ht hs))

theorem Mild.unique (h : Mild p n e l u Y) (h' : Mild p n e l u Z) (hi : Y l = Z l) :
    EqOn Y Z (Icc l u) := by
  obtain ⟨_,_,hb⟩ := h.continuous_dependence hh hL he h'
  intro t ht
  have h₀ : 0 ≤ p.h := by linarith
  have hv := hb t ht
  rw [obs_sub p h₀,obs_sub p h₀,hi,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hv
  apply obs_injective h₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_sq_le_sq (by simpa using hv) le_rfl) (norm_nonneg _)))

theorem Mild.flow (h : Mild p n e l u Y) : Flow p n e l u Y :=
  ⟨h,fun _ ht _ hz hi => hz.unique hh hL he (h.prefix ht) hi⟩

theorem Mild.stop (h : Mild p n e l u Y) (hf : First (aMean ∘ Y) l u p.ρ) :
    Stop p n e l u Y := ⟨h.flow hh hL he,hf⟩


end FoldManifolds

