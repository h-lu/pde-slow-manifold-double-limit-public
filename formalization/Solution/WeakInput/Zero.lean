module
public import Solution.WeakInput.Full
public import Solution.Transport.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slow heat flow on all retained coordinates in the uncoupled case
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}
variable {v₀ v₁ : W} {Y₁ Y₂ : E} {D₁ D₂ D₃ D₄ : ℝ}
variable {v₂ : W} {K₀ : ℝ} {k' : Critical}

theorem Extended.zero_slow (hy : Extended p n e L T Y) (hg : p.R.g = 0) (j : ℕ)
    (hτ : τ ∈ Icc L T) (ht : t ∈ Icc L T) :
    (Y t).snd j = Real.exp (-(e*μ p j*(t-τ)))*(Y τ).snd j := by
  obtain ⟨F,hv,hf⟩ := hy
  have h : Heat (e*μ p j) L T (fun s => (Y s).snd j) (fun _ => 0) := by
    apply heat_of_ode ((slowRow j).continuous.comp_continuousOn hv.2.1) continuousOn_const
    intro s hs
    have h₁ := (hf s (Ioo_subset_Icc_self hs)).2
    have h₂ := (hv.ode hs j).2
    have h₃ : (F s).snd j = 0 := by
      rw [(h₁.2 _).2]
      by_cases hj : j = 0 <;> simp [slow,hg,mode,atField,hj]
    rwa [h₃] at h₂
  simpa only [response,mul_zero,intervalIntegral.integral_zero,add_zero,neg_mul] using
    h.between continuousOn_const hτ ht

theorem IncrementData.zero_prefix (h : IncrementData p n e E₀ c y₀ Z G₀)
    (g : CutDomain p l K b C) (he : 0 < e) (hg : p.R.g = 0)
    (hj : j < J p e) (hr : J p e ≤ r) :
    (partialPath Z G₀ r 0).snd j = (partialPath Z G₀ (J p e) 0).snd j := by
  have h₀ := observation_mem g.order g.entry he h.room
  have h₁ : last p e ∈ stepInterval p e := right_mem_Icc.mpr (h₀.1.trans h₀.2)
  have hu := h.terminal he.le le_rfl hr (sub_pos.mp (slowGap_positive g.length he hj))
  rw [WithLp.sub_snd,lp.coeFn_sub,Pi.sub_apply,sub_eq_zero,
    (h.extended r).zero_slow hg j h₀ h₁,(h.extended _).zero_slow hg j h₀ h₁] at hu
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hu

end FoldManifolds
