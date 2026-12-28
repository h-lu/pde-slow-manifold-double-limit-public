module
public import Solution.Shadow.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing both weights from the mixed boundary equations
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

theorem Diffusion.scale (h : Diffusion ν 0 T f g) (σ : ℝ) :
    Diffusion ν 0 T (fun t => σ • f t) (fun t => σ • g t) := by
  refine ⟨h.order,h.cont.const_smul σ,h.load.const_smul σ,fun t ht j => ?_⟩
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  convert (h.ode t ht j).const_mul σ using 1
  ring

def offsetLoad (p : Data) (n : ℕ) (e L : ℝ) (Y : Path) (t : ℝ) (x : E) :=
  cutForce p n e t (Y t) - cutForce p n e t (Y t-x) + pt (L • P n x.fst) 0

def along (A : ℝ → E → E) (Z : Path) : Path := fun t => A t (Z t)

theorem offsetLoad_fluc (p : Data) (n : ℕ) (e L : ℝ) (Y : Path) (t : ℝ) (x : E) :
    fluc n (offsetLoad p n e L Y t x) := by
  apply fluc.add ((cutForce_fluc _ _ _ _ _).sub (cutForce_fluc _ _ _ _ _))
  exact ⟨⟨by rw [pt_fst,P_smul,P_idem],P_zero _⟩,rfl⟩

namespace WeightedCorrection
variable (q : WeightedCorrection p n e a L N α T R (adjustedLoad σ α A) (adjustedInput σ I) V)
include q

theorem first :
    (correctionPath σ α V 0).fst = I (correctionPath σ α V 0).snd := by
  simp only [correctionPath,unpackTrack,pt_fst,pt_snd,fieldWeight_start,one_smul,q.start]
  rfl

theorem fluc_path (ht : t ∈ Icc 0 T) : fluc n (correctionPath σ α V t) :=
  unpackTrack_fluc (q.support _ ht) _ _ _

theorem fast_path :
    Diffusion (fun j => μ p j + L) 0 T (fun t => (correctionPath σ α V t).fst)
      (fun t => (A t (correctionPath σ α V t)).fst) := by
  have h := q.fast.weight α
  have hν : (fun j => ShadowData.fastRate p L α j + α) = fun j => μ p j + L := by
    ext1 j; unfold ShadowData.fastRate; ring
  rw [hν] at h
  apply h.load_eq
  intro t _
  simp only [weightedField,adjustedLoad,packTrack,correctionPath,
    smul_inv_smul₀ (fieldWeight_pos _ _ _).ne']

theorem slow_path (hs : 0 < σ) :
    Diffusion (fun j => e*μ p j) 0 T (fun t => (correctionPath σ α V t).snd)
      (fun t => (A t (correctionPath σ α V t)).snd) := by
  have h := (q.slow.scale σ).weight α
  have hν : (fun j => ShadowData.slowRate p e α j + α) = fun j => e*μ p j := by
    ext1 j; unfold ShadowData.slowRate; ring
  rw [hν] at h
  apply h.load_eq
  intro t _
  simp only [weightedField,adjustedLoad,packTrack,correctionPath,smul_comm σ (fieldWeight α 0 t)⁻¹,
    smul_inv_smul₀ hs.ne',smul_inv_smul₀ (fieldWeight_pos _ _ _).ne']

theorem size_pair (hs : σ ∈ Ioc 0 1) (ht : t ∈ Icc 0 T) :
    ‖correctionPath σ α V t‖ ≤ 2 * Real.exp (-α*t) * (L/a*‖I 0‖) := by
  have hh := (unpackTrack_norm hs α t (V t)).trans (mul_le_mul_of_nonneg_left (q.size t ht).2.1
    (mul_nonneg (by norm_num) (fieldWeight_pos _ _ _).le))
  simpa only [fieldWeight,sub_zero,adjustedInput,smul_zero] using! hh

theorem slow_start (hs : σ ∈ Ioc 0 1) :
    ‖(correctionPath σ α V 0).snd‖ ≤ shadowFactor p a N * Real.sqrt e * (L/a*‖I 0‖) := by
  rw [correctionPath,unpackTrack,pt_snd,fieldWeight_start,one_smul,norm_smul,
    Real.norm_of_nonneg hs.1.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ?_
  simpa only [adjustedInput,smul_zero] using (q.size 0 (left_mem_Icc.mpr q.fast.order)).2.2

end WeightedCorrection

end FoldManifolds
