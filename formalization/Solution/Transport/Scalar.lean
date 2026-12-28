module
public import Solution.Prefix.Costs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reimposing the observation at intermediate times
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {t τ u a e E₀ M : ℝ} {Z Y : Path}

theorem scalar_decay {f : ℝ → ℝ} (hf : ContinuousOn f (Icc τ u))
    (hd : ∀ s ∈ Ioo τ u, ∃ d, |d| ≤ a/2*|f s| ∧ HasDerivAt f (-a*f s+d) s)
    (ht : t ∈ Icc τ u) :
    |f t| ≤ Real.exp (-(a*(t-τ))/2)*|f τ| := by
  have hg := gronwall_of_deriv (k := -a) (hf.mul hf) (fun s hs => by
    obtain ⟨d,hd',h'⟩ := hd s hs
    have h₁ := ((le_abs_self (f s * d)).trans_eq (abs_mul _ _)).trans
      (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))
    rw [mul_left_comm,← sq, sq_abs] at h₁
    refine ⟨_,?_,h'.mul h'⟩
    simp only [Pi.mul_apply]
    linarith) ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_abs,← Real.exp_nat_mul,show (2:ℕ)*(-(a*(t-τ))/2) = -a*(t-τ)
    by push_cast; ring]
  simpa only [Pi.mul_apply,sq] using hg

theorem Mixed.observe (h : Mixed p n e τ j a Z Y) (t : ℝ) :
    Mixed p n e t j ((Y t).snd j) Z Y := ⟨rfl,h.2⟩

theorem OneStep.rescale (h : OneStep p n e E₀ M)
    (hz : Extended p n e (past p e) (last p e) Z)
    (hj : J p e ≤ j) (hn : keeps n j) (hy : Mixed p n e τ j a Z Y)
    (ht : t ∈ Icc 0 (horizon p e)) (ht' : t ∈ stepInterval p e) :
    ‖Y t‖ ≤ M*|(Y t).snd j| := by
  obtain ⟨V,_,hv,hb⟩ := h t ht j hj hn _ hz.continuous (fun _ ht => hz.fluc ht) ((Y t).snd j)
  have h₀ := (hb t ht').1
  simpa only [sub_self,mul_zero,Real.exp_zero,one_smul,← hv _ (hy.observe t) ht'] using h₀


end FoldManifolds
