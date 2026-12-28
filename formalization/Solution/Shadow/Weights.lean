module
public import Solution.Shadow.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conversion between product and physical coordinates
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

def unpackTrack (σ α t : ℝ) (x : Twin) :=
  pt (fieldWeight α 0 t • x.1) (fieldWeight α 0 t • σ • x.2)

def packTrack (σ α t : ℝ) (x : E) : Twin :=
  ((fieldWeight α 0 t)⁻¹ • x.fst, (fieldWeight α 0 t)⁻¹ • σ⁻¹ • x.snd)

def adjustedLoad (σ α : ℝ) (A : ℝ → E → E) (t : ℝ) (x : Twin) :=
  packTrack σ α t (A t (unpackTrack σ α t x))

def adjustedInput (σ : ℝ) (I : X → X) (y : X) := I (σ • y)

def correctionPath (σ α : ℝ) (V : ℝ → Twin) : Path := fun t => unpackTrack σ α t (V t)

theorem packTrack_cont (σ α : ℝ) :
    Continuous (fun x : ℝ × E => packTrack σ α x.1 x.2) := by
  have hh := ((fieldWeight_cont α 0).comp (continuous_fst (Y := E))).inv₀
    (fun x => (fieldWeight_pos _ _ _).ne')
  exact (hh.smul (fastCL.continuous.comp continuous_snd)).prodMk
    (hh.smul ((slowCL.continuous.comp continuous_snd).const_smul σ⁻¹))

theorem unpackTrack_cont (σ α : ℝ) :
    Continuous (fun x : ℝ × Twin => unpackTrack σ α x.1 x.2) := by
  have hh := (fieldWeight_cont α 0).comp (continuous_fst (Y := Twin))
  exact pt_continuous (hh.smul (continuous_fst.comp continuous_snd))
    (hh.smul ((continuous_snd.comp continuous_snd).const_smul σ))

theorem unpack_pack (hs : 0 < σ) (α t : ℝ) (x : E) :
    unpackTrack σ α t (packTrack σ α t x) = x := by
  have hh := (fieldWeight_pos α 0 t).ne'
  simp only [unpackTrack,packTrack,smul_inv_smul₀ hh,smul_comm σ (fieldWeight α 0 t)⁻¹,
    smul_inv_smul₀ hs.ne']
  rfl

theorem P_smul (n : ℕ) (c : ℝ) (x : X) : P n (c • x) = c • P n x :=
  (projectionCL n).map_smul _ _

theorem packTrack_fluc (h : fluc n x) (σ α t : ℝ) :
    fluc n (twin (packTrack σ α t x)) := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  simp only [bMean] at h₃
  simp only [fluc,retained,twin,packTrack,pt_fst,pt_snd,bMean,P_smul,h₁,h₂,lp.coeFn_smul,
    Pi.smul_apply,h₃,smul_zero,and_self]

theorem unpackTrack_fluc (h : fluc n (twin x₁)) (σ α t : ℝ) :
    fluc n (unpackTrack σ α t x₁) := by
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  simp only [bMean,twin,pt_fst,pt_snd] at h₁ h₂ h₃
  simp only [fluc,retained,unpackTrack,pt_fst,pt_snd,bMean,P_smul,h₁,h₂,lp.coeFn_smul,
    Pi.smul_apply,h₃,smul_zero,and_self]

theorem unpackTrack_norm (hs : σ ∈ Ioc 0 1) (α t : ℝ) (x : Twin) :
    ‖unpackTrack σ α t x‖ ≤ 2 * fieldWeight α 0 t * ‖x‖ := by
  have hh := fieldWeight_pos α 0 t
  refine (norm_pt_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hh.le,Real.norm_of_nonneg hs.1.le,
    mul_assoc,two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le _) hh.le)
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
      (norm_snd_le _)) hh.le)

theorem unpackTrack_sub (σ α t : ℝ) (x y : Twin) :
    unpackTrack σ α t x - unpackTrack σ α t y = unpackTrack σ α t (x-y) := by
  simp only [unpackTrack,pt_sub,Prod.fst_sub,Prod.snd_sub,smul_sub]

theorem unpackTrack_small (hs : σ ∈ Ioc 0 1) (ha : 0 ≤ α) (ht : 0 ≤ t) (hx : ‖x₁‖ ≤ R) :
    ‖unpackTrack σ α t x₁‖ ≤ 2*R := by
  have hh : fieldWeight α 0 t ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha) (sub_nonneg.mpr ht))
  exact (unpackTrack_norm hs _ _ _).trans
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hh)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hx (by norm_num)))

end FoldManifolds
