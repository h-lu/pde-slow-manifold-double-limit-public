module
public import Solution.Observed.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The low-coordinate launch and matching its physical data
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
variable {c₀ : ℕ → ℝ}
variable {q : PreparedModel p} {z₀ : Corridor q} {j₀ : PathBounds z₀} {B₀ R₀ : ℝ}

namespace ObservedStart
variable (h : ObservedStart p n e φ k f)
  (g : WaveLaunch p n l K b C M e (past p e) T δ A k)
  (hi : φ (past p e) = A (past p e))
include h g hi

theorem starter_value (ht : t ∈ stepInterval p e) (hw : ‖w‖ < 2*p.r) :
    starterMap p n e f (par t w) =
      bare p n e (past p e) (A (past p e)) k (activeLow p n e w) t := by
  obtain ⟨hm,hl⟩ := activeLow_mem n e hw
  change f.start (activeLow p n e w) t = _
  rw [h.seed.bare g.toForceJets g.small hm hl ht,hi]

theorem velocity (ht : t ∈ Ioo (past p e) (last p e)) (hw : ‖w‖ < 2*p.r) :
    baseColumn p n e f (par t w) (par 1 0) =
      freeVelocity p n e (past p e) (A (past p e)) k (activeLow p n e w) t := by
  have hd := ((h.smooth _ (Ioo_subset_Icc_self ht) _ hw).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (par_hasDerivAt t w)
  rw [baseColumn_apply,par_fst,one_smul,freeVelocity,freeTime]
  congr 1
  refine (hd.congr_of_eventuallyEq ?_).deriv.symm
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (h.starter_value g hi (Ioo_subset_Icc_self hs) hw).symm

theorem direction (ht : t ∈ stepInterval p e) (hw : ‖w‖ < 2*p.r) (hv : activeLow p n e v = v) :
    baseColumn p n e f (par t w) (par 0 v) =
      freeColumn p n e (past p e) (A (past p e)) k (activeLow p n e w) v t := by
  have he : HasFDerivAt (fun z => par t z) parLabel w := by
    have he : (fun z => par t z) = fun z => par t 0 + parLabel z := by ext1; simp [par_add]
    rw [he]; exact parLabel.hasFDerivAt.const_add _
  have hd := ((h.smooth _ ht _ hw).differentiableAt one_ne_zero).hasFDerivAt.comp w he
  let B := fun z => bare p n e (past p e) (A (past p e)) k z t
  have hd' : B ∘ activeLow p n e =ᶠ[𝓝 w] starterMap p n e f ∘ (fun z => par t z) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with z hz
    exact (h.starter_value g hi ht hz).symm
  have hh := (g.toLaunchTime.labels g.toForceJets g.data (A (past p e))
    (activeLow_mem n e hw).1.2 ht).hasFDerivAt.comp w (activeLow p n e).hasFDerivAt
  have heq := DFunLike.congr_fun ((hd.congr_of_eventuallyEq hd').unique hh) v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hv] at heq
  rw [baseColumn_label]
  exact heq

end ObservedStart

namespace WaveLaunch
variable (g : WaveLaunch p pde l K b C M e (past p e) T δ A k)
    (hd : RootStability p δ N) (ht : 0 ∈ Icc (past p e) T)
include g hd ht

theorem observed_entry_error (h : TurnBudget p l b C M N D₀ H L B e j U)
    (hx : ObservedStart p pde e φ k f) (he : φ (past p e) = A (past p e))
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

theorem ObservedStart.end_le (h : ObservedStart p n e (S.A e) k f)
    (ha : Anchored p S e f) (hm : Homogeneous p e D₁ (past p e) (S.endA e) (S.A e))
    (g : WaveLaunch p n l K b C M e (past p e) T δ A k)
    (hR : WaveReserve p l K b C M e (past p e) u T δ₀ A) :
    S.endA e ≤ u := by
  refine first_le_of_common hm.2.2.2.1 hR.exit ?_
  intro s hs hu
  have ht : s ∈ Icc (past p e) T := ⟨g.start.2.trans hs.1,by linarith [hR.later,hR.gap]⟩
  have hv := h.low_value g (hR.initial hm).symm
    (Icc_subset_Icc_right hm.2.2.2.2.2.1.le hs) (zero_mem_ballN n
      (by linarith [g.domain.radius] : 0 < 2*p.r)) (clip_zero _)
  rw [(ha.2.2 s hs).2,g.centered ht,scalarLift,meanPath,pt_add,add_zero] at hv
  simpa [aMean] using congrArg aMean hv


end FoldManifolds

