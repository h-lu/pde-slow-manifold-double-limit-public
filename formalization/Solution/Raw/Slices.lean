module
public import Solution.Raw.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse estimate at a single finite-rank time slice
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

theorem moment_finite (hn : 0 < n) (he : e ≤ 1) (hy : retained n y) (m : ℕ) :
    moment p e m y ≤ μ p n * mass m y := by
  unfold moment mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [rowMoment,rowEnergy,mul_add]
  by_cases hj : j < n
  · have hμ := μ_mono p hj.le
    exact add_le_add (mul_le_mul_of_nonneg_right hμ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (μ_nonneg _ _) he).trans hμ) (sq_nonneg _))
  simp [coord_eq_zero_of_P hn hy.1 (not_lt.mp hj),coord_eq_zero_of_P hn hy.2 (not_lt.mp hj)]

theorem LaunchTime.reverse (d : LaunchTime p e τ) (h : ForceJets p l K b C M)
    (hn : 0 < n) :
    ∃ H > 0, ∀ Y Z, Extended p n e τ (last p e) Y → Extended p n e τ (last p e) Z →
      ∀ t ∈ launchSpan p e τ, ‖Y τ-Z τ‖ ≤ H * ‖Y t-Z t‖ := by
  let c := forceLip p l b C
  let B := backRate (μ p n) (c^2) τ (last p e)
  have hi := sub_nonneg.mpr d.length.le
  have hp : 0 ≤ B := by unfold B backRate; have := μ_nonneg p n; positivity
  refine ⟨Real.exp (B*(last p e-τ)/2),Real.exp_pos _,fun Y Z hy hz t ht => ?_⟩
  have hd := hy.evolution.difference hz.evolution
  have h₁ := left_mem_Icc.mpr d.length.le
  have h₂ : (∀ᶠ m in atTop, moment p e m ((Y-Z) τ) ≤ μ p n*mass m ((Y-Z) τ)) :=
    Eventually.of_forall fun m => moment_finite hn d.one (hd.2.2.2.1 _ h₁) _
  have hj := hd.backward_growth d.small.1.le (sq_nonneg c)
    (fun r hr => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
        (h.strong d.small (d.range hr) n _ _) _) h₂ ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← Real.exp_nat_mul,show (2:ℕ) = 2 from rfl,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hj.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hp)) (sq_nonneg _))

theorem LaunchTime.separate (d : LaunchTime p e τ) (h : ForceJets p l K b C M)
    (hg : EntranceData p n k) (hn : 0 < n) (a : ℝ) :
    ∃ H > 0, ∀ t ∈ launchSpan p e τ, ∀ w v : W, ‖w‖ < 2*p.r → ‖v‖ < 2*p.r →
      ‖clip n w-clip n v‖ ≤ H * ‖bare p n e τ a k w t-bare p n e τ a k v t‖ := by
  obtain ⟨H,hH,hu⟩ := d.reverse h hn
  refine ⟨H,hH,fun t ht w v hw hv => ?_⟩
  obtain ⟨h₁,hy⟩ := d.solution h hg a hw
  obtain ⟨h₂,hz⟩ := d.solution h hg a hv
  refine le_trans ?_ (hu _ _ hy hz t ht)
  rw [h₁,h₂,← norm_ext,show ext (clip n w-clip n v) = ext (clip n w)-ext (clip n v) from
    extLI.map_sub _ _]
  exact WithLp.norm_snd_le _ (plainSeed p n a k w-plainSeed p n a k v)

theorem separate_lift (x y : E) (w v : W) (hx : retained n x) (hy : retained n y)
    {H : ℝ} (hp : 0 ≤ H) (hh : ‖clip n w-clip n v‖ ≤ H * ‖x-y‖) :
    ‖w-v‖ ≤ (H+2) * ‖x+slowAxis (w-clip n w)-(y+slowAxis (v-clip n v))‖ := by
  let a := w-clip n w
  let b := v-clip n v
  let z := x+slowAxis a-(y+slowAxis b)
  have he : restrictPair n z = x-y := by
    unfold z a b
    rw [map_sub,map_add,map_add,slowAxis_difference,slowAxis_difference,
      restrictPair_of_retained hx,restrictPair_of_retained hy,add_zero,add_zero]
  have hd : ‖x-y‖ ≤ ‖z‖ := he ▸ restrictPair_norm n z
  have ht : ‖a-b‖ ≤ 2*‖z‖ := by
    have hi : slowAxis (a-b) = z-(x-y) := by rw [map_sub]; unfold z; abel
    rw [← slowAxis_norm,hi,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_right hd _)
  rw [show w-v = clip n w-clip n v+(a-b) by unfold a b; abel,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hh.trans (mul_le_mul_of_nonneg_left hd hp)) ht)

end FoldManifolds

