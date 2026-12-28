module
public import Solution.Cut.Smooth
public import Solution.Elliptic.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cutoff point with its moving mean and the derivative in time and state
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {K b C M s i t e : ℝ} {n j l k : ℕ} {x y : E} {z a : ℝ × E} {F : Scalar}

def cutMap (p : Data) (e : ℝ) (a : ℝ × E) := cutPoint p e a.1 a.2
def cutDiff (p : Data) (e : ℝ) (x : E) (z : ℝ × E) :=
  pt (fderiv ℝ (cut p) x.fst z.2.fst)
    (flat (-e*z.1) + fderiv ℝ (cut p) x.snd z.2.snd)
def orderSize (p : Data) (i : ℝ) (z : ℝ × E) := |z.1| + ‖obs p i z.2‖

theorem orderSize_nn (p : Data) (i : ℝ) (z : ℝ × E) : 0 ≤ orderSize p i z :=
  add_nonneg (abs_nonneg _) (norm_nonneg _)

theorem pt_contDiffAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V → X} {a : V} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ k f a) (hg : ContDiffAt ℝ k g a) :
    ContDiffAt ℝ k (fun z => pt (f z) (g z)) a :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff.contDiffAt.comp a (hf.prodMk hg)

theorem obs_fst_bound (p : Data) (s : ℝ) (x : E) :
    ‖lower p s x.fst‖ ≤ ‖obs p s x‖ := WithLp.norm_fst_le _ (obs p s x)

theorem obs_snd_bound (p : Data) (s : ℝ) (x : E) :
    ‖lower p s x.snd‖ ≤ ‖obs p s x‖ := WithLp.norm_snd_le _ (obs p s x)

theorem cutDiff_apply (hχ : Cutoff p.χ) (hd : 0 < p.d) (e : ℝ) (x : E) (z : ℝ × E) :
    cutDiff p e x z = pt (cutD hχ hd x.fst z.2.fst)
      (flat (-e*z.1) + cutD hχ hd x.snd z.2.snd) := by
  rw [cutDiff,(cut_hasFDerivAt hχ hd _).fderiv,(cut_hasFDerivAt hχ hd _).fderiv]

variable (hχ : Cutoff p.χ) (hd : 0 < p.d)
include hχ hd

theorem cutMap_smooth (e : ℝ) : ContDiff ℝ 1 (cutMap p e) := by
  have hc := cut_smooth hχ hd
  apply contDiff_iff_contDiffAt.mpr
  intro a
  have hu : ContDiff ℝ 1 (fun a : ℝ × E => cut p a.2.fst) :=
    hc.comp (fastCL.contDiff.comp contDiff_snd)
  have hv : ContDiff ℝ 1 (fun a : ℝ × E => cut p a.2.snd) :=
    hc.comp (slowCL.contDiff.comp contDiff_snd)
  have hb : ContDiff ℝ 1 (fun a : ℝ × E => flat (clock p e a.1)) :=
    flatLI.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_fst))
  exact pt_contDiffAt hu.contDiffAt (hb.add hv).contDiffAt

theorem cutMap_fderiv (e : ℝ) (a z : ℝ × E) :
    fderiv ℝ (cutMap p e) a z = cutDiff p e a.2 z := by
  let P₁ := ContinuousLinearMap.fst ℝ ℝ E
  let P₂ := ContinuousLinearMap.snd ℝ ℝ E
  have hc : HasFDerivAt (fun y : ℝ × E => clock p e y.1) ((-e) • P₁) a := by
    rw [show (-e) • P₁ = -(e • P₁) by apply ContinuousLinearMap.ext; intro b; simp]
    exact (P₁.hasFDerivAt.const_smul e).const_sub p.b
  have hb := flatLI.toContinuousLinearMap.hasFDerivAt.comp a hc
  have hu := (cut_hasFDerivAt hχ hd a.2.fst).comp a (fastCL.comp P₂).hasFDerivAt
  have hv := (cut_hasFDerivAt hχ hd a.2.snd).comp a (slowCL.comp P₂).hasFDerivAt
  rw [cutDiff_apply hχ hd]
  exact pt_fderiv hu (hb.add hv) z

theorem cutDiff_bound (he : e ∈ Ioc 0 1) (hs : s ≤ p.h) (x : E) (z : ℝ × E) :
    ‖obs p s (cutDiff p e x z)‖ ≤ (1+cutConstant p.χ) * orderSize p s z := by
  have ha : |-e*z.1| ≤ |z.1| := by
    rw [abs_mul,abs_neg,abs_of_pos he.1]
    exact mul_le_of_le_one_left (abs_nonneg _) he.2
  rw [cutDiff_apply hχ hd]
  refine (pair_norm_le _).trans ?_
  change ‖lower p s (cutD hχ hd x.fst z.2.fst)‖ +
      ‖lower p s (flat (-e*z.1) + cutD hχ hd x.snd z.2.snd)‖ ≤ _
  rw [lower_add p hs,lower_flat p hs]
  refine (add_le_add (cutD_order hχ hd hs _ _)
    ((norm_add_le _ _).trans (add_le_add ((norm_flat _).trans_le ha)
      (cutD_order hχ hd hs _ _)))).trans ?_
  have hm : 0 ≤ 1+4*(profileConstant p.χ:ℝ) := by positivity
  unfold cutConstant orderSize
  linarith [mul_le_mul_of_nonneg_left (obs_fst_bound p s z.2) hm,
    mul_le_mul_of_nonneg_left (obs_snd_bound p s z.2) hm,norm_nonneg (obs p s z.2),
    mul_nonneg hm (abs_nonneg z.1)]

end FoldManifolds
