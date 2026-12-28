module
public import Solution.Lower.Differential
public import Solution.Lower.Widths
public import Solution.RawWave.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A physical single mode from the linearized entrance map
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}


def entryWave (p : Data) (e : ℝ) (A : ℝ → ℝ) (k : Critical) (i : ℕ) (a : ℝ) :=
  (a*waveSlow p pde e (past p e) A k i 0) • modeLabel i

theorem tail_scaled_mode (hi : 0 < i) (a b : ℝ) :
    tail (a • (b • axis i)) = (a*b) • modeLabel i := by
  rw [smul_smul,← modeLabel_ext hi,← extLI_apply,← map_smul,extLI_apply,tail_ext]

namespace WaveLaunch
variable (g : WaveLaunch p pde l K b C M e (past p e) T δ A k)
    (hd : RootStability p δ N) (ht : 0 ∈ Icc (past p e) T)
include g hd ht

theorem entry_size (h : TurnBudget p l b C M N D₀ H L B e j U) (ha : 0 ≤ a) (i : ℕ) :
    |a*waveSlow p pde e (past p e) A k i 0| ≤ U*a := by
  have hh := hd.free_norm g.toForceJets g.toLaunchTime g.data (A (past p e)) g.zero_ball
    (modeLabel i) (g.span ht)
  rw [modeLabel_norm,mul_one] at hh
  rw [abs_mul,abs_of_nonneg ha,mul_comm]
  exact mul_le_mul_of_nonneg_right (((coord_le _ _).trans
    (WithLp.norm_snd_le _ _)).trans (hh.trans h.free)) ha

theorem entry_error (h : TurnBudget p l b C M N D₀ H L B e j U)
    (hx : StartChart p pde e φ k f) (he : φ (past p e) = A (past p e))
    (hi : 0 < i) (hi' : i < J p e) (ha : a ∈ Ico 0 (2*p.r)) :
    ‖zEntry f (a • modeLabel i) - entryWave p e A k i a‖ ≤ U*a^2 := by
  have hw : a • modeLabel i ∈ ballN pde (2*p.r) :=
    ⟨clip_pde _,(mode_smul_norm _ ha.1 i).trans_lt ha.2⟩
  have hh := hd.free_remainder g.toForceJets g.toLaunchTime g.data (A (past p e)) hw.2 (g.span ht)
  rw [mode_smul_norm _ ha.1,g.centered ht] at hh
  have hr := hh.trans (mul_le_mul_of_nonneg_right h.change (sq_nonneg _))
  have hl := (norm_tail_le _).trans ((WithLp.norm_snd_le _ _).trans hr)
  have hs : freeColumn p pde e (past p e) (A (past p e)) k 0 (a • modeLabel i) 0 =
      a • singlePair i (waveFast p pde e (past p e) A k i 0)
        (waveSlow p pde e (past p e) A k i 0) := by
    rw [← g.single hi ht]
    exact map_smul _ _ _
  have h₀ : 0 ∈ Icc 0 (horizon p e) :=
    ⟨le_rfl,by have := g.entry; have := g.small.1; unfold horizon; positivity⟩
  rw [zEntry,hx.low_value g he h₀ hw (wave_low hi hi' a)]
  rw [hs,WithLp.sub_snd,WithLp.sub_snd,scalarLift,pt_snd,sub_zero,
    WithLp.smul_snd,singlePair,pt_snd,← tailCL_apply,map_sub,tailCL_apply,tailCL_apply,
    tail_scaled_mode hi] at hl
  rw [WithLp.add_snd,meanPath,pt_snd,← tailCL_apply,map_add,tailCL_apply,tailCL_apply,tail_flat,add_zero]
  exact hl

end WaveLaunch

theorem EntryGraph.inverse_compare (h : EntryGraph p n e C k f)
    (hw : w ∈ ballN n (p.r/2)) (hv : v ∈ ballN n p.r) :
    ‖f.inverse w - v‖ ≤ 4/3*‖w-zEntry f v‖ := by
  have hz := h.2.2.2.2.2.1 _ (h.1 hw)
  have hi := hz.2.2.2.2 _ (mem_image_of_mem (zEntry f) hv)
  rwa [(h.2.2.2.2.1 _ hv).1] at hi

theorem EntryGraph.inverse_size (h : EntryGraph p n e C k f)
    (hw : ‖w‖ ≤ p.r/4) (hr : 0 < p.r) :
    ‖f.inverse (clip n w)‖ ≤ 4/3*‖w‖ := by
  have hz : (0:W) ∈ ballN n p.r := ⟨clip_zero _,by rwa [norm_zero]⟩
  have hm : clip n w ∈ ballN n (p.r/2) :=
    ⟨clip_idem _ _,(norm_clip_le _ _).trans_lt (by linarith)⟩
  have hi := h.inverse_compare hm hz
  rw [h.2.2.1,sub_zero,sub_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (norm_clip_le _ _) (by norm_num))

end FoldManifolds

