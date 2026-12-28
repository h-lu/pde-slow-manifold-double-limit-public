module
public import Solution.Boundary.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absolute summation of the restored boundary corrections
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

theorem SquareBound.inner_le {f g : ℕ → ℝ} (hf : SquareBound m n a f)
    (hg : SquareBound m n d g) :
    ∑ j ∈ Finset.Ico m n, f j*g j ≤ a*d :=
  (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul
    (Real.sqrt_le_iff.mpr ⟨hf.nn,hf.sum⟩) (Real.sqrt_le_iff.mpr ⟨hg.nn,hg.sum⟩)
    (Real.sqrt_nonneg _) hf.nn)

def edgeCost (p : Data) (N : ℝ) := 2*(seriesConstant p)^2 + edgeRate p N*seriesConstant p

theorem edgeCost_nn (hL : 0 < p.L) (hb : 0 < p.b) (hN : 0 < N) : 0 ≤ edgeCost p N := by
  have := edgeRate_pos hL hb hN
  unfold edgeCost seriesConstant; positivity

theorem edge_sum {v : ℕ → E} {D₀ : ℕ → ℝ} (hh : 1/2 < p.h) (hL : 0 < p.L)
    (hb : 0 < p.b) (hN : 0 < N) (hm : 0 < m) (hp : 0 ≤ P₀)
    (hd : SquareBound m n 1 D₀) (hv : ∀ j ∈ Ico m n, ‖v j‖ ≤
      2*P₀ * rowDecay p j^2 + edgeRate p N*P₀*(rowDecay p j*D₀ j)) :
    ‖∑ j ∈ Finset.Ico m n, v j‖ ≤ edgeCost p N*P₀*(m:ℝ)^(-deltaH p) := by
  have hc := SquareBound.decay hh hm n
  have hr := edgeRate_pos hL hb hN
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj =>
    hv j (Finset.mem_Ico.mp hj))).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h₀ : (m:ℝ)^(-deltaH p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hm) (neg_nonpos.mpr (deltaH_pos p hh).le)
  have h₁ : (seriesConstant p*(m:ℝ)^(-deltaH p))^2 ≤ (seriesConstant p)^2 * (m:ℝ)^(-deltaH p) := by
    rw [mul_pow,sq ((m:ℝ)^(-deltaH p))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h₀) (sq_nonneg _)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hc.sum.trans h₁) (by positivity))
    (mul_le_mul_of_nonneg_left (hc.inner_le hd) (by positivity))).trans_eq ?_
  unfold edgeCost
  ring

def edgeBlock (p : Data) (n : ℕ) (e i : ℝ) (f : Frame) (x u : D) (m r : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.Ico m r, restoreWeight p e x.fst r j t • obs p i (jetEdge p n e f x u j t)

theorem activeHigh_norm (p : Data) (n : ℕ) (e : ℝ) (x : D) : ‖activeHigh p n e x‖ ≤ ‖x.snd‖ :=
  (norm_high_le _ _ _).trans (norm_clip_le _ _)

theorem ChainGate.edges {r : ℕ} (g : ChainGate p l b C M e H N R) (h : CutDomain p l K b C)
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
  · have hy := h.tilt_bounds g.parameter gj.toStepGate (wide_step hx)
      (hf.extended hx j).continuous (hf.mixed hx ha) (hs.le hj)
    exact gj.restore_edge h g.parameter hx hτ hy hu hv hi hj.2 t
  rw [hf.edge_zero hx ha,Pi.zero_apply,obs_zero hi,smul_zero,norm_zero]
  have := edgeRate_pos gj.length gj.entry gj.pos
  have := rowDecay_pos p gj.row
  positivity

end FoldManifolds
