module
public import Solution.Continuation.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The tested diagonal in every observed norm of the linearized equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}
variable {U₀ : ℝ}
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g₀ : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
  (hr : DiagonalTest p n e j (D₀^6)) (hn : keeps n j)

theorem selectedFast_observed (hi : i ≤ p.h) (k : ℕ) (x : E) :
    obs p i (selectedFast k x) = selectedFast k (obs p i x) := by
  have h₀ : lower p i 0 = 0 := (lowerCL hi).map_zero
  simp only [selectedFast,fastUnit_smul,obs,pt_fst,pt_snd,h₀,← selectRows_single,lower_selectRows hi]

theorem fastDiagonal_project (hi : i ≤ p.h) (p₀ : (ℝ × E) →L[ℝ] E) (k : ℕ) (x : E) :
    (obs p i (p₀ (0,selectedFast k x))).fst k =
      fastRow k (p₀ (0,fastUnit k)) * (obs p i x).fst k := by
  rw [selectedFast,show ((0:ℝ),x.fst k • fastUnit k) = x.fst k • ((0:ℝ),fastUnit k) by simp,
    map_smul,obs_smul hi,WithLp.smul_fst,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change _ * lower p i _ k = ((p₀ _).fst k) * lower p i _ k
  rw [lower_coord p hi,lower_coord p hi]
  ring

include h he g₀ hr in
theorem DiagonalTest.linear (hc : ContinuousOn Z (stepInterval p e))
    (hz : ∀ t ∈ stepInterval p e, fluc n (Z t)) (hi : i ∈ Icc (-p.h) p.h) (Y : Path) :
    BandFeedback p e j (forceLip p l b C) (remoteBase p l b C e) D₀
      (obs p i ∘ Y) (fun t => obs p i (rhsJac p n e t (Z t) (0,Y t))) := by
  have hs (t) (ht : t ∈ stepInterval p e) :=
    h.step_feedback he g₀.parameter.2 g₀.row ht hi n (Z t) (Y t)
  refine ⟨fun _ ht => (hs _ ht).1,fun t ht => ?_,fun k hk => ?_⟩
  · rw [mul_assoc]
    exact (coord_le _ _).trans (hs _ ht).2.1
  refine ⟨_,hr k hk Z hc hz,fun t ht => ?_⟩
  have h₁ := (h.step_feedback he g₀.parameter.2 g₀.row ht hi n (Z t)
    (Y t - selectedFast k (Y t))).2.2 k hk
  rw [show ((0:ℝ),Y t - selectedFast k (Y t)) =
      ((0:ℝ),Y t) - ((0:ℝ),selectedFast k (Y t)) by rw [Prod.mk_sub_mk,sub_self],
    map_sub,obs_sub p hi.2,obs_sub p hi.2,WithLp.sub_fst,lp.coeFn_sub,Pi.sub_apply,
    fastDiagonal_project hi.2,selectedFast_observed hi.2,selectedSlow_remove] at h₁
  exact h₁

theorem BandFeedback.replace_path (h : BandFeedback p e j L R D₀ Y F)
    (he : EqOn Y Z (stepInterval p e)) : BandFeedback p e j L R D₀ Z F := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun k hk => ?_⟩
  · rw [← he ht]; exact h.total _ ht
  · rw [← he ht]; exact h.slow _ ht
  · obtain ⟨a,ha,hf⟩ := h.fast _ hk
    exact ⟨a,ha,fun t ht => by rw [← he ht]; exact hf _ ht⟩

end FoldManifolds

