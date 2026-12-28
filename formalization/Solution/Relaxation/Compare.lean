module
public import Solution.Relaxation.Costs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-time comparison to the attracting branch on the entrance strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

theorem incoming_distance {z : X} {w w' : E} :
    ‖w-w'‖ ≤ ‖w.fst-z‖+‖w.snd-w'.snd‖+‖z-w'.fst‖ := by
  have hi := pair_norm_le (w-w')
  rw [fast_sub,slow_sub] at hi
  linarith only [hi,norm_sub_le_norm_sub_add_norm_sub w.fst z w'.fst]

theorem MovingFields.early_reduced
    (hy : MovingFields p n l K b C e u r a Y) (hz : ReducedMotion p n K b v Z)
    (h : ForceJets p l K b C M) (hs : Sections p) (hc : StripGain p l b C D₀ c)
    (hr : RootModulus p K b D₀ D₁) (he : e ≤ p.b)
    (ht : T ∈ Icc 0 u) (hT : e*T ≤ v) (hT' : e*T ≤ 2*p.b)
    (hx : ∀ t ∈ Icc 0 T, ‖Y t-rootState p‖ ≤ D₀)
    (hx' : ∀ t ∈ Icc 0 (e*T), ‖Z t-rootState p‖ ≤ D₀)
    (hA : 0 ≤ A) (h₀ : ‖Y 0-Z 0‖ ≤ A * delay p e) :
    ∀ t ∈ Icc 0 T, ‖Y t-Z (e*t)‖ ≤ earlyGain p l b C D₁ c * ((A+1)*delay p e) := by
  have hpos := hy.rate
  have h₁ := h.prices hs ⟨hpos,hy.parameter⟩ hr.positive
  obtain ⟨y,hh,hi,hb⟩ := hz.linear h hr ⟨hpos,hy.parameter⟩ ht.1 hT hx' h₁.damp
  have hE := hpos.le.trans h₁.error
  have hd := mul_nonneg h₁.price hE
  have hf := ((hy.heat_fast.restrict le_rfl ht.1 ht.2).shift_rate (-pb p)).sub hh
  have hg := (hy.physical.slow_input.restrict le_rfl ht.1 ht.2).sub (hz.scaled hpos ht.1 hT)
  have hfast (t) (hw : t ∈ Icc 0 T) :
      ‖(Y t).fst-(retime e Z t).fst‖ ≤
      ‖(Y t).fst-y t‖+linearError p l b C D₁ * delay p e :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl
      (by rw [linearError,mul_assoc]; exact hb _ hw))
  intro t hw
  have hv := hc.coupled.gain hpos hd hf hg (fun j => le_add_of_nonneg_left (μ_nonneg p j))
    (fun j => mul_nonneg hpos.le (μ_nonneg p j))
    (fun t hw => by
      have hu := Icc_subset_Icc_right ht.2 hw
      have hv := retime_mem hpos hT hw
      exact h₁.fast (norm_nonneg _) (hfast _ hw) (h.fast_comparison hs ⟨hpos.le,he⟩
        (hy.region _ hu) (hz.region _ hv) (hy.physical.retained hu).1 (hz.elliptic _ hv).2.1.1
        hc (hx _ hw) (hx' _ (retime_mem hpos le_rfl hw))))
    (fun t hw => by
      have hu := Icc_subset_Icc_right ht.2 hw
      have hv := retime_mem hpos hT hw
      rw [Pi.sub_apply,← smul_sub,norm_smul,Real.norm_of_nonneg hpos.le,mul_assoc]
      refine mul_le_mul_of_nonneg_left (h₁.slow (by positivity)
        (incoming_distance.trans (add_le_add le_rfl ?_))
        (h.slow_comparison ⟨hpos.le,he⟩ (hy.region _ hu) (hz.region _ hv) n)) hpos.le
      rw [linearError,mul_assoc]
      exact hb _ hw)
    hw (T := 2*p.b) (by rw [sub_zero]; exact
      (mul_le_mul_of_nonneg_left hw.2 hpos.le).trans hT')
  have hlast := incoming_distance (w := Y t) (w' := retime e Z t) (z := y t)
  have hcost := h₁.linear
  refine hlast.trans ((add_le_add hv (hb t hw)).trans ?_)
  simp only [Pi.sub_apply,hi,fastPath,slowPath,retime,mul_zero]
  have hi₁ := WithLp.norm_fst_le _ (Y 0-Z 0)
  have hi₂ := WithLp.norm_snd_le _ (Y 0-Z 0)
  rw [fast_sub] at hi₁
  rw [slow_sub] at hi₂
  have hh₁ : 0 ≤ coupledGain c (2*p.b) := by
    have := hc.coupled.cpos; unfold coupledGain; positivity
  rw [earlyGain,add_mul,← mul_assoc (Real.sqrt _),← linearError]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hE (le_add_of_nonneg_left hA)) hcost)
  rw [mul_assoc (coupledGain _ _)]
  refine mul_le_mul_of_nonneg_left ?_ hh₁
  linarith only [hi₁,hi₂,h₀,hE,mul_nonneg (mul_nonneg h₁.price hA) hE]


end FoldManifolds
