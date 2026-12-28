module
public import Solution.Shadow.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Componentwise Lipschitz estimates in the weighted sup norm
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a h v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}
variable {A : ℝ → E → E} {I : X → X} {V : ℝ → Twin} {x₁ x₂ : Twin}

structure FeedbackBound (L a e N R : ℝ) (G : E → E) : Prop where
  fast : ∀ x, ‖x‖ ≤ 2*R → ∀ y, ‖y‖ ≤ 2*R →
    ‖(G x).fst - (G y).fst‖ ≤ (L-8*a)*‖x.fst-y.fst‖ + N*‖x.snd-y.snd‖
  slow : ∀ x, ‖x‖ ≤ 2*R → ∀ y, ‖y‖ ≤ 2*R →
    ‖(G x).snd - (G y).snd‖ ≤ e*N*‖x-y‖

theorem unpackTrack_bounds (hs : 0 < σ) (α t : ℝ) (x y : Twin) :
    ‖(unpackTrack σ α t x).fst-(unpackTrack σ α t y).fst‖ ≤ fieldWeight α 0 t*‖x-y‖ ∧
    ‖(unpackTrack σ α t x).snd-(unpackTrack σ α t y).snd‖ ≤
      fieldWeight α 0 t*(σ*‖x-y‖) := by
  have hh := (fieldWeight_pos α 0 t).le
  rw [← WithLp.sub_fst,← WithLp.sub_snd,unpackTrack_sub,unpackTrack,pt_fst,pt_snd,
    norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hh,Real.norm_of_nonneg hs.le]
  exact ⟨mul_le_mul_of_nonneg_left (norm_fst_le _) hh,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_snd_le _) hs.le) hh⟩

theorem adjustedLoad_bounds (hs : σ ∈ Ioc 0 1) (ha : 0 < a)
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hL : 10*a ≤ L)
    (hN : 0 < N) (hc : N*σ ≤ a) (he : 0 < e)
    (h : FeedbackBound L a e N R (A t))
    (hx : ‖x₁‖ ≤ R) (hy : ‖x₂‖ ≤ R) :
    ‖(adjustedLoad σ α A t x₁).1 - (adjustedLoad σ α A t x₂).1‖ ≤ (L-6*a)*‖x₁-x₂‖ ∧
    ‖(adjustedLoad σ α A t x₁).2 - (adjustedLoad σ α A t x₂).2‖ ≤
      (σ⁻¹*(2*N))*e*‖x₁-x₂‖ := by
  have h₁ := unpackTrack_small hs hα ht hx
  have h₂ := unpackTrack_small hs hα ht hy
  have h₃ := unpackTrack_bounds hs.1 α t x₁ x₂
  have hw := fieldWeight_pos α 0 t
  simp only [adjustedLoad,packTrack,← smul_sub,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hw).le,Real.norm_of_nonneg (inv_pos.mpr hs.1).le,
    inv_mul_le_iff₀ hw]
  constructor
  · refine (h.fast _ h₁ _ h₂).trans ((add_le_add
      (mul_le_mul_of_nonneg_left h₃.1 (show 0 ≤ L-8*a by linarith))
      (mul_le_mul_of_nonneg_left h₃.2 hN.le)).trans ?_)
    have h₄ := mul_le_mul_of_nonneg_right (show N*σ ≤ 2*a by linarith)
      (mul_nonneg hw.le (norm_nonneg (x₁-x₂)))
    linarith only [h₄]
  · have hi := h.slow _ h₁ _ h₂
    rw [unpackTrack_sub] at hi
    exact (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left
      (unpackTrack_norm hs α t (x₁-x₂)) (mul_pos he hN).le))
        (inv_pos.mpr hs.1).le).trans_eq (by ring)

theorem feedback_continuous {U W : Type*} [NormedAddCommGroup U] [TopologicalSpace W]
    {S : Set ℝ} {f : ℝ → U → U} {Y : ℝ → U} {H : U → U}
    {g : ℝ → U → W} {h : ℝ → W → U}
    (hf : ContinuousOn (fun v : ℝ × U => f v.1 v.2) (S ×ˢ univ))
    (hy : ContinuousOn Y S) (hH : Continuous H)
    (hg : Continuous (fun v : ℝ × U => g v.1 v.2))
    (hh : Continuous (fun v : ℝ × W => h v.1 v.2)) :
    ContinuousOn (fun v : ℝ × W => g v.1
      (f v.1 (Y v.1) - f v.1 (Y v.1 - h v.1 v.2) + H (h v.1 v.2))) (S ×ˢ univ) := by
  let V := S ×ˢ (univ : Set W)
  have hc : ContinuousOn (Y ∘ Prod.fst) V := hy.comp continuousOn_fst (fun _ hv => hv.1)
  have hm (x : ℝ × W → U) (hx : ContinuousOn x V) :
      ContinuousOn (fun v => f v.1 (x v)) V :=
    hf.comp (f := fun v : ℝ × W => (v.1,x v)) (continuousOn_fst.prodMk hx)
      (fun v (h' : v ∈ V) => ⟨h'.1,trivial⟩)
  have h₁ := ((hm _ hc).sub (hm _ (hc.sub hh.continuousOn))).add (hH.comp hh).continuousOn
  exact hg.comp_continuousOn (continuousOn_fst.prodMk h₁)

theorem adjustedLoad_cont (σ α : ℝ) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (ht : Icc 0 T ⊆ stepInterval p e)
    (hy : ContinuousOn Y (Icc 0 T)) (n : ℕ) (L : ℝ) :
    ContinuousOn (fun v : ℝ × Twin => adjustedLoad σ α (offsetLoad p n e L Y) v.1 v.2)
      (Icc 0 T ×ˢ univ) := by
  have hc : Continuous (fun x : E => pt (L • P n x.fst) 0) :=
    ptFast.continuous.comp (((projectionCL n).continuous.comp fastCL.continuous).const_smul L)
  exact feedback_continuous (f := cutForce p n e) (H := fun x : E => pt (L • P n x.fst) 0)
    (g := packTrack σ α) (h := unpackTrack σ α)
    ((h.force_continuous he n).mono (prod_mono ht (Subset.refl _))) hy hc
    (packTrack_cont _ _) (unpackTrack_cont _ _)

end FoldManifolds
