module
public import Solution.FixedChart.Original
public import Solution.Lower.Conclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing actual finite and full entrances under the tested estimates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem BandRecovery.labels {E₁ : ℝ} (h : BandRecovery p l n K b C M e H N E₀ δ S)
    (ht : TailBounds p n e E₁ (S.m e n))
    (hh : E₁ * logLoss p (J p e) ≤ 1/2) : LabelControl p n e (S.m e n) := by
  constructor
  intro t hv w hw v hv' hi s hs
  have ha : activeLow p n e w = activeLow p n e v := by
    rw [activeLow_apply,activeLow_apply,hw.1,hv'.1,hi]
  have hb : lead p n e (S.m e n) w = lead p n e (S.m e n) v := by
    simp only [lead,started,ha]
  rw [h.identity hv hw,h.identity hv hv',ha,hb,add_sub_add_comm,add_sub_add_left_eq_sub,
    ← map_sub,sub_sub_sub_cancel_right,← obsCL_apply hs.2,map_add]
  have hd : ‖obsCL hs.2 (slowAxis (w-v))‖ = ‖lower p s (ext (w-v))‖ := by
    change ‖pt (lower p s 0) _‖ = _
    rw [lower_zero p hs.2,pt_slow_norm]
    rfl
  refine (norm_add_le _ _).trans ?_
  rw [hd,two_mul]
  exact add_le_add ((ht.label hv hv' hw hs le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hh.trans (by norm_num)))) le_rfl


theorem BandRecovery.at_low (h : BandRecovery p l n K b C M e H N E₀ δ S)
    (ht : t ∈ Icc 0 (horizon p e)) (hw : w₀ ∈ ballN n (2*p.r)) (hl : low p e w₀ = w₀) :
    (S.m e n).ψ (par t w₀) = lead p n e (S.m e n) w₀ t := by
  have hh := h.remainder_value (h.point ht hw.2).1 le_rfl h.hh
  rw [obs_self,activeHigh_apply,par_snd,hw.1,high,hl,sub_self w₀,ext_zero,
    norm_zero,mul_zero] at hh
  rw [h.identity ht hw,activeLow_eq hw hl,sub_self,map_zero,norm_le_zero_iff.mp hh,add_zero,add_zero]

namespace PricedCharts
variable (h : PricedCharts p l K b C M H₀ a T c δ S)
include h

theorem comparison_input (he : e ∈ Ioc 0 S.ε₀) :
    RankInput p (inputAllowance p l b C) e (S.m e) := by
  have hp := h.root.seedAllowance_pos l b C
  have hr := h.root.radius
  have hl := lengthFactor_pos p
  have hu : 1 ≤ inputAllowance p l b C := by
    unfold inputAllowance
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hp.le) (by positivity)
  obtain ⟨_,_,hv⟩ := h.envelope.2
  obtain ⟨hs,hh⟩ := hv e he
  have hx := hs.small h.exponent.le ⟨he.1,he.2.trans h.small.2.le⟩
  have hs' := hx.1.trans hx.2
  have hd (n : ℕ) := (h.recovery he n).labels (hh n).2.2.1 hs'
  have high (n) (hn : J p e ≤ n) w (hw : ‖w‖ < p.r) s (hi : s ∈ Icc (-p.h) p.h)
      t (ht : t ∈ Icc 0 (horizon p e)) :
      ‖obs p s ((S.m e n).ψ (par t (clip n w))-(S.m e pde).ψ (par t w))‖ ≤
        inputAllowance p l b C * rankRate p s n := by
    have hw' := clip_mem_ballN n (show ‖w‖ < 2*p.r by linarith)
    have hf := ((hh n).2.2.2 hn (par t (clip n w)) ⟨ht,hw'⟩ _ hi).1.trans
      (tail_exponent hs' (Real.exp_pos _).le hn s)
    have hg := (hd pde).restore h.force.length ht ⟨clip_pde _,hw⟩ hi hn
    rw [obs_sub p hi.2] at hf hg ⊢
    refine (norm_sub_le_norm_sub_add_norm_sub _ (obs p s ((S.m e pde).ψ (par t (clip n w))))
      _).trans ((add_le_add hf hg).trans ?_)
    rw [inputAllowance,add_mul]
    exact add_le_add (le_mul_of_one_le_left (rankRate_nonneg _ _ _)
      (le_add_of_nonneg_right hp.le)) le_rfl
  refine ⟨hu,hd,?_,high⟩
  intro n hn w hw s hi
  have ht := left_mem_Icc.mpr (h.recovery he n).horizon_pos.le
  rcases le_total (J p e) n with hn'|hn'
  · exact high n hn' w hw s hi _ ht
  have hw' : ‖w‖ < 2*p.r := by linarith
  have h₀ := h.recovery he n
  have h₁ := h.recovery he pde
  have hf := leading_initial h.force.toCutDomain h₀.chain.parameter h.root hn hn' hw hi
    h₀.seed h₁.seed h₀.entrance h₁.entrance
  rw [← h₀.at_low ht (clip_mem_ballN n hw') (by rw [low,clip_comm,clip_nest hn hn']),
    ← h₁.at_low ht (low_mem ⟨clip_pde _,hw'⟩ p e) (low_idem _ _ _)] at hf
  have hg := (hd pde).restore h.force.length ht ⟨clip_pde _,hw⟩ hi (le_refl (J p e))
  rw [obs_sub p hi.2] at hf hg ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (obs p s ((S.m e pde).ψ (par 0 (low p e w))))
    _).trans ((add_le_add hf hg).trans ?_)
  rw [inputAllowance,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (rankRate_nonneg _ _ _)) (mul_le_mul_of_nonneg_left (rankRate_mono hi.2 hn hn') (by positivity))

end PricedCharts



end FoldManifolds

