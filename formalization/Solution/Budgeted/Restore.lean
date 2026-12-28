module
public import Solution.Budgeted.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The recovered sum of time-face terms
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

theorem BandColumn.restore_edge (g : BandColumn p l b C M e j H N) (h : CutDomain p l K b C)
    (he : e ∈ Ioc 0 p.b) (hx : x ∈ wideSet p e) (hτ : p.b/(4*e) ≤ last p e - x.fst)
    (hy : TiltBounds p e x.fst j H N d (readStep n f j x))
    (hu : |u.fst| ≤ P₀) (hv : pastCost p l b C e x.fst*|u.fst| ≤ P₀) (hi : i ≤ p.h)
    (hm : j < m) (t : ℝ) :
    ‖restoreWeight p e x.fst m j t • obs p i (jetEdge p n e f x u j t)‖ ≤
      2*P₀ * rowDecay p j^2 + edgeRate p N*P₀*(rowDecay p j*d) := by
  let w := restoreWeight p e x.fst m j t
  have hw : 0 < w := restore_pos _ _ _ _ _ _
  have hw' : w ≤ 1 := (le_abs_self _).trans (restoreWeight_bound p he.1.le _ _ hm)
  have hd := hy.size.1
  have hN := g.pos
  have hr := rowDecay_pos p g.row
  have hp := (abs_nonneg _).trans hu
  have hc := pastCost_nonneg h he.1 hx.1.1
  have hf := futureCost_pos g.length g.entry
  rw [norm_smul,Real.norm_of_nonneg hw.le]
  refine (mul_le_mul_of_nonneg_left ((norm_obs_le _ hi _).trans
    (g.jetEdge_bound h he hx u hy t)) hw.le).trans ?_
  rw [mul_add,mul_add w,edgeRate]
  have h₁ := (mul_le_of_le_one_left (by positivity :
    0 ≤ ((j:ℝ)⁻¹)^2*(pastCost p l b C e x.fst*|u.fst|)) hw').trans
      (mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_le_rowDecay p g.row) 2) hv
        (by positivity) (sq_nonneg _))
  have h₂ := (mul_le_of_le_one_left (abs_nonneg u.fst) hw').trans hu
  have h₃ := mul_le_mul (restore_decay g.length g.entry g.ep hτ g.row hm t) hu
    (abs_nonneg _) (by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ N^7*rowDecay p j*d),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ N^2*d)]


theorem BandChain.edges {r : ℕ} (g : BandChain p l b C M e H N R) (h : CutDomain p l K b C)
    (hf : WideSteps p n e f) (hx : x ∈ wideSet p e) (hτ : p.b/(4*e) ≤ last p e - x.fst)
    (hd : ‖activeHigh p n e x‖ ≤ 1) (hu : |u.fst| ≤ P₀)
    (hv : pastCost p l b C e x.fst*|u.fst| ≤ P₀) (hi : i ≤ p.h) (hm : J p e ≤ m) (t : ℝ) :
    ‖edgeBlock p n e i f x u m r t‖ ≤ edgeCost p N*P₀*(m:ℝ)^(-deltaH p) := by
  have hp := (abs_nonneg _).trans hu
  have hs : SquareBound m r 1 (fun j => |activeHigh p n e x j|) :=
    (SquareBound.vector _ _ _).mono hd (fun _ _ => ⟨abs_nonneg _,le_rfl⟩)
  refine edge_sum g.initial.order g.initial.length g.initial.entry g.initial.pos
    ((J_pos p e).trans_le hm) hp hs ?_
  intro j hj
  have gj := g.column _ (hm.trans hj.1)
  by_cases ha : J p e ≤ j ∧ keeps n j
  · have hy := gj.tilt_bounds (g.step n) ha.1 ha.2 (wide_step hx)
      (hf.extended hx j).continuous (fun _ ht => (hf.extended hx j).fluc ht) (hf.mixed hx ha) (hs.le hj)
    exact gj.restore_edge h g.parameter hx hτ hy hu hv hi hj.2 t
  rw [hf.edge_zero hx ha,Pi.zero_apply,obs_zero hi,smul_zero,norm_zero]
  have := edgeRate_pos gj.length gj.entry gj.pos
  have := rowDecay_pos p gj.row
  positivity


end FoldManifolds

