module
public import Solution.Recovery.Seed
public import Solution.Mixed.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation at the first mixed mode
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j : ℕ} {e l u t H K a : ℝ} {Y F : Path} {y z : E}
variable {δ b C : ℝ} {i : ℕ} {k : Critical} {A : ℝ → ℝ} {v w : W} {f : Frame}

def firstRate (p : Data) (e : ℝ) := e * μ p (J p e)

def SeedGap (p : Data) (e L : ℝ) :=
  seedLevel p e + L^2 * stepLength p e + 1 ≤ firstRate p e

theorem firstRate_nn (p : Data) (he : 0 ≤ e) : 0 ≤ firstRate p e :=
  mul_nonneg he (μ_nonneg _ _)

theorem seed_gap (p : Data) (hh : 1/2 < p.h) (hL : 0 < p.L) (hb : 1 ≤ p.B) (L : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), SeedGap p e L := by
  let T := 2 + (rootFluxLip p)^2 + L^2 * (3*p.b+1)
  have hp := μ_pos p hL (show 0 < 1 by decide)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1),
    absorb_inverse_power (T/μ p 1) 2 hb] with e he hJ
  have he' := he.1
  have ha : T ≤ e^2 * (J p e:ℝ) * μ p 1 := by
    have hx := hJ.trans (J_lower p e)
    rw [Real.rpow_neg he'.le,Real.rpow_two] at hx
    field_simp at hx
    linarith
  have hi : T/e ≤ e * (μ p (J p e) - μ p (J p e - 1)) := by
    apply (div_le_iff₀ he').mpr
    have hj := J_pos p e
    rw [μ_eq_mul_sq p (J p e),μ_eq_mul_sq p (J p e - 1),Nat.cast_sub hj,Nat.cast_one]
    have hc : 1 ≤ (J p e:ℝ) := by exact_mod_cast hj
    apply ha.trans
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg e) hp.le) (sub_nonneg.mpr hc)]
  have hr : 2 + (rootFluxLip p)^2 + L^2 * stepLength p e ≤ T/e := by
    rw [le_div_iff₀ he',stepLength,last]
    have hs : (3*p.b/e-past p e)*e ≤ 3*p.b+1 := by
      rw [sub_mul,div_mul_cancel₀ _ he'.ne']
      linarith [he.2,mul_le_mul_of_nonneg_right (past_bounds p hh e).1 he'.le]
    unfold T
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg L),
      mul_le_mul_of_nonneg_left he.2 (show 0 ≤ 2 + (rootFluxLip p)^2 by positivity)]
  unfold SeedGap seedLevel firstRate
  linarith

def seedRecovery (p : Data) (e L : ℝ) :=
  Real.sqrt (Real.exp (backRate (seedLevel p e) (L^2) (past p e) (last p e) * stepLength p e) *
    firstRate p e)

theorem Starter.recover (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (h : CutDomain p i K b C) (hr : RootDomain p δ) (he : e ∈ Ioc 0 p.b)
    (hgap : SeedGap p e (forceLip p i b C)) (hw : ‖w‖ < 2*p.r) (hv : ‖v‖ < 2*p.r)
    (hl : lowRows p e (firstRate p e)
      (started p n e f w (last p e) - started p n e f v (last p e)) z) :
    ‖activeLow p n e w - activeLow p n e v‖ ≤ seedRecovery p e (forceLip p i b C)*‖z‖ := by
  obtain ⟨hy,h₁⟩ := hf.lift hw
  obtain ⟨hz,h₂⟩ := hf.lift hv
  obtain ⟨hw',hw₀⟩ := activeLow_mem n e hw
  obtain ⟨hv',hv₀⟩ := activeLow_mem n e hv
  have ha := hy.evolution.difference hz.evolution
  have hh := ha.recover he.1.le (sq_nonneg _) (fun r hr' => by
    have hb := h.lipschitz he hr' (s := p.h) ⟨by linarith [h.order],le_rfl⟩ n
      (started p n e f w r) (started p n e f v r)
    rw [obs_self,obs_self] at hb
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _) (by
      rw [Pi.sub_apply,h₁,h₂]
      exact hr.seed_level hg he.1.le hw' hv' hw₀ hv₀ A)
    (firstRate_nn p he.1.le) hgap hl
  rw [Pi.sub_apply,h₁,h₂] at hh
  have hs := WithLp.norm_snd_le _ (activeSeed p n e A k w - activeSeed p n e A k v)
  simp only [activeSeed, Function.comp_apply, seed_slow,norm_ext] at hs
  refine hs.trans (le_of_sq_le_sq (hh.trans_eq ?_) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  rw [seedRecovery,mul_pow,Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le (firstRate_nn p he.1.le)),
    mul_assoc]
  rfl

end FoldManifolds
