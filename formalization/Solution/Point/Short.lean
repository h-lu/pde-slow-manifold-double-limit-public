module
public import Solution.Point.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial comparison on the short negative time interval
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

theorem CutDomain.short_estimate (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hy : Extended p n e (past p e) (last p e) Y)
    (hz : Extended p m e (past p e) (last p e) Z) (hs : s ≤ p.h) :
    ‖obs p s (Y 0-Z 0)‖ ≤ ‖obs p s (Y (past p e)-Z (past p e))‖ +
      -past p e * (2*|forceBound p l b C|) := by
  have ht := (past_bounds p h.order e).2.le
  have hl : 0 ≤ last p e := div_nonneg (mul_nonneg (by norm_num) h.entry.le) he.1.le
  have hc := ((hy.evolution.full.difference hz.evolution.full).observed hs).restrict
    le_rfl ht hl
  have hv := hc.stability he.1.le (le_refl (0:ℝ))
    (show 0 ≤ 2*|forceBound p l b C| by positivity)
    (fun t hr => by
      have hr' : t ∈ stepInterval p e := ⟨hr.1,hr.2.trans hl⟩
      rw [zero_mul,add_zero,two_mul]
      exact (norm_obs_le p hs _).trans ((norm_sub_le _ _).trans
        (add_le_add ((h.norm he hr' n _).trans (le_abs_self _))
          ((h.norm he hr' m _).trans (le_abs_self _)))))
    (right_mem_Icc.mpr ht)
  simpa only [Function.comp_apply,Pi.sub_apply,zero_sub,zero_mul,Real.exp_zero,one_mul] using hv

def seedAllowance (p : Data) (l : ℕ) (b C : ℝ) :=
  2*inverseScale p + (rootLip p+1) * lengthFactor p * p.r + 2*|forceBound p l b C|

theorem RootDomain.seedAllowance_pos (hd : RootDomain p δ) (l : ℕ) (b C : ℝ) :
    0 < seedAllowance p l b C := by
  have := inverseScale_pos hd.length
  have := lengthFactor_pos p
  have := hd.radius
  have := hd.lip
  unfold seedAllowance
  positivity

theorem past_le_rank (hs : s ∈ Icc (-p.h) p.h) (hn : 0 < n) (hnj : n ≤ J p e) :
    -past p e ≤ rankRate p s n := by
  rw [past,neg_neg]
  exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (J_pos p e))
    (show -2*p.h-6 ≤ s-p.h by linarith [hs.1])).trans (rankRate_mono hs.2 hn hnj)

theorem leading_initial (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hd : RootDomain p δ) (hn : 0 < n) (hnj : n ≤ J p e) (hw : ‖w₀‖ < p.r)
    (hs : s ∈ Icc (-p.h) p.h) {k k' : Critical}
    (hy : Starter p n e B k m₀) (hz : Starter p pde e B k' m₁)
    (hg : EntranceData p n k) (hg' : EntranceData p pde k') :
    ‖obs p s (lead p n e m₀ (clip n w₀) 0-lead p pde e m₁ (low p e w₀) 0)‖ ≤
      seedAllowance p l b C * rankRate p s n := by
  have hw' : ‖w₀‖ < 2*p.r := by linarith [hd.radius]
  have hc := (norm_clip_le n _).trans_lt hw'
  have hl := (norm_clip_le (J p e) _).trans_lt hw'
  have ht := hd.raw_rank hg hg' hn hl hs e
  rw [clip_nest hn hnj,translated_sub,← seed_sub p e B] at ht
  have hu := h.short_estimate he (hy.lift hc).1 (hz.lift hl).1 hs.2
  have ha : activeLow p n e (clip n w₀) = clip n w₀ := by
    rw [activeLow_apply,clip_idem,low,clip_comm,clip_nest hn hnj]
  have hb : activeLow p pde e (clip (J p e) w₀) = clip (J p e) w₀ := by
    rw [activeLow_apply,clip_pde,low,clip_idem]
  rw [(hy.lift hc).2,(hz.lift hl).2,activeSeed,activeSeed,Function.comp_apply,
    Function.comp_apply,ha,hb] at hu
  rw [lead,lead,Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  refine hu.trans ?_
  have hpos := one_pos.trans_le hd.lip
  have hlen := lengthFactor_pos p
  rw [seedAllowance,add_mul, mul_comm (2*|_|)]
  exact add_le_add (ht.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left ((norm_clip_le _ _).trans hw.le)
      (by positivity)) _) (rankRate_nonneg _ _ _)))
    (mul_le_mul_of_nonneg_right (past_le_rank hs hn hnj) (by positivity))


end FoldManifolds

