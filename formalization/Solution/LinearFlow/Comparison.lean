module
public import Solution.LinearFlow.Tails
public import Solution.Mixed.Reweight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared forcing versus Galerkin error in weighted trajectory norms
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t s K B R : ℝ} {Y Z F G : Path} {x y : E}

theorem Evolution.change_source (h : Evolution p n e l u Y F) (hf : EqOn F G (Icc l u)) :
    Evolution p n e l u Y G :=
  ⟨h.1,h.2.1,h.2.2.1.congr hf.symm,h.2.2.2.1,fun j =>
    ⟨(h.2.2.2.2 j).1.congr (fun _ _ => rfl)
        (fun _ hr => congrArg (fastRow j) (hf hr)),
      (h.2.2.2.2 j).2.congr (fun _ _ => rfl)
        (fun _ hr => congrArg (slowRow j) (hf hr))⟩⟩

theorem Extended.evolution (h : Extended p n e l u Y) :
    Evolution p n e l u Y (fun t => cutForce p n e t (Y t)) := by
  obtain ⟨_,hi,hh⟩ := h
  exact hi.change_source fun _ ht => (hh _ ht).2.eq

theorem Evolution.with_source_error (h : Evolution p n e l u Y F) (he : 0 ≤ e)
    (hg : ContinuousOn G (Icc l u)) (hk : 0 ≤ K)
    (h₁ : ∀ r ∈ Icc l u, ‖F r + G r‖ ≤ K * ‖Y r‖)
    (h₂ : ∀ t ∈ Icc l u, ‖∫ r in l..t, heatPair p e (t-r) (G r)‖ ≤ R)
    (ht : t ∈ Icc l u) : ‖Y t‖ ≤ Real.exp (K*(t-l)) * (‖Y l‖ + R) := by
  refine gronwall_integral hk h.2.1.norm (A := ‖Y l‖ + R) (fun a ha => ?_) ht
  have hi : ‖∫ r in l..a, heatPair p e (a-r) ((F+G) r)‖ ≤ ∫ r in l..a, K*‖Y r‖ :=
    intervalIntegral.norm_integral_le_of_norm_le ha.1 (Eventually.of_forall fun r hr =>
      (heatPair_norm _ _ _ _).trans (h₁ r (Icc_subset_Icc_right ha.2 (Ioc_subset_Icc_self hr))))
        (((h.2.1.norm.const_mul K).mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1)
  have heq : (∫ r in l..a, heatPair p e (a-r) (F r)) =
      (∫ r in l..a, heatPair p e (a-r) ((F+G) r)) - ∫ r in l..a, heatPair p e (a-r) (G r) := by
    rw [← intervalIntegral.integral_sub (heatPair_integrableOn _ _ (h.2.2.1.add hg) ha)
      (heatPair_integrableOn _ _ hg ha)]
    simp only [← heatPair_sub,Pi.add_apply,add_sub_cancel_right]
  rw [h.integral he ha,duhamel,heq,add_assoc,add_comm R]
  exact (norm_add_le _ _).trans (add_le_add (heatPair_norm _ _ _ _)
    ((norm_sub_le _ _).trans (add_le_add hi (h₂ _ ha))))

theorem Evolution.rank_compare (h : Evolution p n e l u Y F) (h' : Evolution p m e l u Z G)
    (hL : 0 < p.L) (he : e ∈ Ioc 0 1) (hs : s ∈ Icc (-p.h) p.h)
    (hn : 0 < n) (hk : 0 ≤ K) (hb : 0 ≤ B) (hg : ∀ r ∈ Icc l u, ‖G r‖ ≤ B)
    (hf : ∀ r ∈ Icc l u, ‖obs p s (F r - restrictPair n (G r))‖ ≤ K*‖obs p s (Y r-Z r)‖)
    (ht : t ∈ Icc l u) :
    ‖obs p s (Y t-Z t)‖ ≤ Real.exp (K*(t-l)) *
      (‖obs p s (Y l-Z l)‖ + inverseScale p / e * (n:ℝ)^(s-p.h-2) * B) := by
  let H := fun r => obs p s (G r - restrictPair n (G r))
  have hc : ContinuousOn H (Icc l u) :=
    (obs_continuous hs.2).comp_continuousOn (h'.2.2.1.sub
      ((restrictPair n).continuous.comp_continuousOn h'.2.2.1))
  refine (((h.full.difference h'.full).observed hs.2).with_source_error he.1.le
    hc hk (fun r hr => ?_) (fun _ ha => omitted_integral hL he hs hn ha hb hg) ht)
  dsimp only [H,Function.comp_apply,Pi.sub_apply]
  rw [obs_sub p hs.2,obs_sub p hs.2,sub_add_sub_cancel,← obs_sub p hs.2]
  exact hf _ hr

end FoldManifolds

