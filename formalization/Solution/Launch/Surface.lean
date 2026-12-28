module
public import Solution.Launch.Bare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full finite-dimensional label and time surface from the raw entrance
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

theorem truncateRate (p : Data) (n j : ℕ) : |min (μ p j) (μ p n)| ≤ μ p n := by
  rw [abs_of_nonneg (le_min (μ_nonneg _ _) (μ_nonneg _ _))]
  exact min_le_right _ _

def finiteFlux (p : Data) (n : ℕ) : W →L[ℝ] X :=
  diagonalCL (truncateRate p n) ∘L extLI.toContinuousLinearMap ∘L clipCL n

theorem finiteFlux_apply (p : Data) (hn : 0 < n) (w : W) (j : ℕ) :
    finiteFlux p n w j = μ p j * ext (clip n w) j := by
  change diagonal _ (ext (clip n w)) j = _
  rw [diagonal_apply (truncateRate p n)]
  by_cases hj : j < n
  · rw [min_eq_left (μ_mono p hj.le)]
  rw [ext_clip,P_apply,ite_eq_right (show ¬keeps n j from not_or.mpr ⟨hn.ne',hj⟩),mul_zero,mul_zero]

def plainSpeed (p : Data) (n : ℕ) (e τ a : ℝ) (k : Critical) (w : W) :=
  cutForce p n e τ (plainSeed p n a k w) - pt (baseFlux p n k w) (e • finiteFlux p n w)

theorem plain_compatible (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r)
    (hn : 0 < n) (e τ a : ℝ) :
    Compatible p e (plainSeed p n a k w) (cutForce p n e τ (plainSeed p n a k w))
      (plainSpeed p n e τ a k w) := by
  intro j
  have h₀ : μ p j * flat (a-ub p) j = 0 := by
    by_cases hj : j = 0
    · rw [hj,μ_zero,zero_mul]
    rw [flat_apply,ite_eq_right hj,mul_zero]
  constructor
  · change (cutForce p n e τ (plainSeed p n a k w)).fst j - baseFlux p n k w j =
      -(μ p j)*(baseLift p n k w j + flat (a-ub p) j) + _
    rw [neg_mul,mul_add,hg.flux hw,h₀,add_zero]
    ring
  · rw [plainSpeed,slow_sub,lp.coeFn_sub,Pi.sub_apply,pt_snd,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,finiteFlux_apply p hn]
    change _ = -(e*μ p j)*ext (clip n w) j + _
    ring

namespace LaunchTime
variable (d : LaunchTime p e τ) (h : ForceJets p l K b C M) (hg : EntranceData p n k)
  (hd : RootDomain p δ)
include d h hg hd

theorem speed (a : ℝ) (hw : ‖w‖ < 2*p.r) :
    ContinuousAt (plainSpeed p n e τ a k) w := by
  have hi := (h.rhs_smooth d.small (d.range (left_mem_Icc.mpr d.length.le))
    n (plainSeed p n a k w)).continuousAt
  have hc := hi.comp (f := fun u => (τ,plainSeed p n a k u))
    (continuousAt_const.prodMk_nhds (plainSeed_smooth hg hw a).continuousAt)
  have hs : Continuous (fun u => e • finiteFlux p n u) :=
    (continuous_const (y := e)).smul (finiteFlux p n).continuous
  exact hc.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous.continuousAt.comp
    ((hd.flux_smooth hg hw).continuousAt.prodMk_nhds hs.continuousAt))

theorem surface (a : ℝ) (hn : 0 < n) :
    ∃ V, TimeSurface τ (last p e) {w | ‖w‖ < 2*p.r} (bare p n e τ a k) V ∧
      ∀ w, ‖w‖ < 2*p.r → Pulse p n e τ (bare p n e τ a k w) 1 (V w) ∧
        V w τ = plainSpeed p n e τ a k w := by
  let S := {w : W | ‖w‖ < 2*p.r}
  let Y := bare p n e τ a k
  have hy (w : W) (hw : w ∈ S) := (d.solution h hg a hw).2
  have hy₀ : ContinuousOn (fun w => Y w τ) S :=
    fun _ hw => (d.initial h hg a hw).continuousAt.continuousWithinAt
  choose! V hv hv₀ using fun w (hw : w ∈ S) =>
    d.pulse h (hy _ hw).continuous n 1 (plainSpeed p n e τ a k w)
  have hc : ContinuousOn (fun w => V w τ) S :=
    (show ContinuousOn (plainSpeed p n e τ a k) S from
      fun _ hw => (d.speed h hg hd a hw).continuousWithinAt).congr (fun _ hw => hv₀ _ hw)
  have hl (t : ℝ) (ht : t ∈ launchSpan p e τ) (w : W) (hw : w ∈ S) :=
    d.labels h hg a hw ht
  refine ⟨V,⟨d.length,isOpen_lt continuous_norm continuous_const,?_,hl,
    d.column_continuous h hy hv hy₀ hc,?_⟩,fun w hw => ⟨hv w hw,hv₀ w hw⟩⟩
  · intro w hw
    refine d.velocity h (hy _ hw) (hv _ hw) ?_
    rw [hv₀ _ hw,evalForce,(d.solution h hg a hw).1]
    exact plain_compatible hg hw hn e τ a
  refine active_columns hn (fun z hz => labelDiff_clip (bare_clip p n e τ a k)
    (hl _ hz.1 _ hz.2)) (fun v => ?_)
  refine d.column_continuous h hy (fun _ hw => d.columns h hg a hw v) hy₀ ?_
  have hc' : ContinuousOn (fderiv ℝ (plainSeed p n a k)) S :=
    fun _ hw => ((plainSeed_smooth hg hw a).continuousAt_fderiv one_ne_zero).continuousWithinAt
  exact (hc'.clm_apply (continuousOn_const (c := v))).congr
    (fun _ hw => DFunLike.congr_fun (d.initial h hg a hw).fderiv v)

end LaunchTime

end FoldManifolds
