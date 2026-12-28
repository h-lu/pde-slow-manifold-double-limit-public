module
public import Solution.Starter.Seeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compatibility of the starting path with the unbounded diffusion operator
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

def initialRate (p : Data) (e : ℝ) (j : ℕ) := if j < J p e then μ p j else 0

theorem initialRate_bound (p : Data) (e : ℝ) (j : ℕ) : |initialRate p e j| ≤ μ p (J p e) := by
  by_cases hj : j < J p e
  · rw [initialRate,ite_eq_left hj,abs_of_nonneg (μ_nonneg p _)]
    exact μ_mono p hj.le
  rw [initialRate,ite_eq_right hj,abs_zero]
  exact μ_nonneg p _

def slowFlux (p : Data) (e : ℝ) : W →L[ℝ] X :=
  diagonalCL (initialRate_bound p e) ∘L extLI.toContinuousLinearMap

theorem slowFlux_apply (hw : low p e w = w) (j : ℕ) :
    slowFlux p e w j = μ p j * ext w j := by
  change diagonal (initialRate p e) (ext w) j = _
  rw [diagonal_apply (initialRate_bound p e)]
  by_cases hj : j < J p e
  · rw [initialRate,ite_eq_left hj]
  have hk : ¬keeps (J p e) j := not_or.mpr ⟨(J_pos p e).ne',hj⟩
  have hz : ext w j = 0 := by rw [← hw,low,ext_clip,P_apply,ite_eq_right hk]
  simp [hz]

def seedSpeed (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (k : Critical) (w : W) :=
  cutForce p n e (past p e) (seed p e A k w) -
    pt (baseFlux p n k w) (e • slowFlux p e w)

theorem seed_compatible (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r))
    (ha : low p e w = w) (A : ℝ → ℝ) :
    Compatible p e (seed p e A k w) (cutForce p n e (past p e) (seed p e A k w))
      (seedSpeed p n e A k w) := by
  intro j
  have hf := hg.flux hw.2 j
  rw [baseLift_apply hw] at hf
  have h₀ : μ p j * flat (A (past p e)-ub p) j = 0 := by
    by_cases hj : j = 0
    · rw [hj,μ_zero,zero_mul]
    rw [flat_apply,ite_eq_right hj,mul_zero]
  constructor
  · change (cutForce p n e (past p e) (seed p e A k w)).fst j - baseFlux p n k w j = -(μ p j)*(baseField p k w j +
      flat (A (past p e)-ub p) j) + _
    rw [neg_mul,mul_add,hf,h₀,add_zero]
    ring
  · rw [seedSpeed,slow_sub,lp.coeFn_sub,Pi.sub_apply,pt_snd,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,slowFlux_apply ha]
    change _ = -(e*μ p j)*ext w j + _
    ring

theorem RootDomain.speed_bound (hd : RootDomain p δ) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (he' : e ≤ 1) (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r))
    (hr : 2*p.r ≤ 1) (A : ℝ → ℝ) :
    ‖seedSpeed p n e A k w‖ ≤ forceBound p l b C + (1+(J p e:ℝ)^2*μ p 1) := by
  have hl : past p e ≤ last p e := (past_bounds p h.order e).2.le.trans
    (div_nonneg (mul_nonneg (by norm_num) h.entry.le) he.1.le)
  unfold seedSpeed
  refine (norm_sub_le _ _).trans (add_le_add (h.norm he (left_mem_Icc.mpr hl) n _)
    ((norm_pt_le _ _).trans (add_le_add (hd.flux_bound hg hw.2) ?_)))
  rw [norm_smul,Real.norm_of_nonneg he.1.le,← μ_eq_mul_sq]
  refine (mul_le_of_le_one_left (norm_nonneg _) he').trans
    ((diagonal_norm_le (initialRate_bound p e) (ext w)).trans ?_)
  rw [norm_ext]
  exact mul_le_of_le_one_right (μ_nonneg _ _) (hw.2.le.trans hr)

theorem RootDomain.speed_continuous (hd : RootDomain p δ)
    (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (A : ℝ → ℝ) :
    ContinuousAt (seedSpeed p n e A k ∘ activeLow p n e) w := by
  have hi := (h.rhs_smooth he (left_mem_Icc.mpr (h.interval he).le)
    n (activeSeed p n e A k w)).continuousAt
  have hc := hi.comp (f := fun u => (past p e,activeSeed p n e A k u))
    (continuousAt_const.prodMk_nhds (activeSeed_smooth hg hw e A).continuousAt)
  have hf := (hd.flux_smooth hg (activeLow_mem n e hw).1.2).continuousAt.comp
    (activeLow p n e).continuous.continuousAt
  have hs := ((continuous_const (y := e)).smul ((slowFlux p e).continuous.comp
    (activeLow p n e).continuous) : Continuous (fun u => e • slowFlux p e (activeLow p n e u)))
  exact hc.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous.continuousAt.comp
    (hf.prodMk_nhds hs.continuousAt))


end FoldManifolds
