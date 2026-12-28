module
public import Solution.Continuation.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower control of the moving slow coordinate
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n m j k : ℕ} {K b C M e τ s t r i H ζ θ L R U D₀ a u z : ℝ}
  {Y Z F G W₀ V : Path} {x y w v : E} {f g : ℝ → ℝ}
variable {U₀ : ℝ}
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g₀ : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H D₀)
  (hr : DiagonalTest p n e j (D₀^6)) (hn : keeps n j)

theorem BandGate.small_return (g : BandGate p e j L R H D₀) (hU : 0 ≤ U)
    (hU' : U ≤ D₀^6) (hc : 0 ≤ a) (hc' : a ≤ H) :
    4 * (timeSpan p e * (e*L*(U*rowDecay p j))) * a ≤ 1 := by
  have hd := g.pos
  have hδ := rowDecay_pos p g.row
  have hs := sub_nonneg.mpr g.span
  have ht : 0 ≤ timeSpan p e := hs
  have hL := g.lip
  have he := g.ep
  have h₁ : timeSpan p e * (e*L*(U*rowDecay p j)) ≤ D₀^8*rowDecay p j :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul ((mul_le_of_le_one_left hL (by linarith [g.parameter.2])).trans le_rfl)
        (mul_le_mul_of_nonneg_right hU' hδ.le) (by positivity) hL) ht).trans
          (g.scale_area hδ.le 6)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (hc'.trans g.uniform) hc (by positivity)).trans ?_
  rw [show 4*(D₀^8*rowDecay p j)*D₀ = 4*(D₀^9*rowDecay p j) by ring]
  exact (g.pow_budget (by norm_num) hδ.le 9).trans
    ((g.pow_mono hδ.le (by decide : 10 ≤ 32)).trans g.small)

include h he g₀ hn in
theorem ForceJets.moving_datum (ho : OneStep p n e U U₀) (hj : J p e ≤ j)
    (hU : 0 ≤ U) (hU' : U ≤ D₀^6) (hH : strongStep p l b C ≤ H)
    (hc : ContinuousOn Z (stepInterval p e)) (hz : ∀ t ∈ stepInterval p e, fluc n (Z t))
    (hτ : τ ∈ stepInterval p e) (hy : Mixed p n e τ j a Z Y) :
    tilt p e τ j 0 * |(Y 0).snd j| ≤ 4 * strongStep p l b C * |a| := by
  have hδ := rowDecay_pos p g₀.row
  have h₁ := h.slow_from he g₀ hc hτ hy (by positivity)
    (fun _ ht => ho.zero_rest h.entry h.order he.1 hj hn hc hz hy ht)
  have h₂ := g₀.small_return hU hU' (show 0 ≤ strongStep p l b C from (Real.exp_pos _).le) hH
  have h₃ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg ((Y 0).snd j))
  have h₄ : |(Y 0).snd j| ≤ 4*strongStep p l b C*|tilt p e 0 j τ*a| := by
    linarith only [h₃,h₁]
  refine (mul_le_mul_of_nonneg_left h₄ (tilt_pos _ _ _ _ _).le).trans_eq ?_
  rw [abs_mul,abs_of_pos (tilt_pos _ _ _ _ _),mul_left_comm,← mul_assoc (tilt _ _ _ _ _),
    tilt,tilt,← Real.exp_add,← mul_add,sub_add_sub_cancel,sub_self,mul_zero,Real.exp_zero,one_mul]

end FoldManifolds

