module
public import Solution.Boundary.Sources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering decay at observations separated from the terminal face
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

def futureCost (p : Data) := 16/(μ p 1*p.b)

theorem futureCost_pos (hL : 0 < p.L) (hb : 0 < p.b) : 0 < futureCost p := by
  have := μ_pos p hL (by decide : 0 < 1)
  unfold futureCost; positivity

theorem restore_pos (p : Data) (e τ : ℝ) (m j : ℕ) (t : ℝ) : 0 < restoreWeight p e τ m j t :=
  div_pos (pastWeight_pos _ _ _ _ _) (tilt_pos _ _ _ _ _)

theorem restore_pulse (hL : 0 < p.L) (he : 0 < e) (hj : 0 < j) (hm : j < m)
    (τ t : ℝ) :
    restoreWeight p e τ m j t * pulse (bandWidth p e j) (last p e) t ≤
      Real.exp (-(bandWidth p e j)*(last p e-τ)) := by
  have h₁ := bandWidth_pos hL he hj
  have h₂ : -(bandWidth p e j)*|t-last p e| ≤ -(bandWidth p e j)*(last p e-t) :=
    mul_le_mul_of_nonpos_left ((le_abs_self _).trans_eq (abs_sub_comm _ _)) (neg_nonpos.mpr h₁.le)
  rcases le_total t τ with ht|ht
  · refine (mul_le_of_le_one_left (pulse_pos _ _ _).le
      ((le_abs_self _).trans (restoreWeight_bound p he.le τ t hm))).trans ?_
    exact Real.exp_le_exp.mpr (h₂.trans (mul_le_mul_of_nonpos_left
      (sub_le_sub_left ht _) (neg_nonpos.mpr h₁.le)))
  rw [restoreWeight,pastWeight_future p he.le _ ht,one_div,tilt,← Real.exp_neg,pulse,
    ← Real.exp_add,Real.exp_le_exp]
  linarith only [h₂,mul_le_mul_of_nonneg_right (bandWidth_le_rate hL he hj) (sub_nonneg.mpr ht)]

theorem restore_decay (hL : 0 < p.L) (hb : 0 < p.b) (he : 0 < e)
    (hτ : p.b/(4*e) ≤ last p e-τ) (hj : 0 < j) (hm : j < m) (t : ℝ) :
    restoreWeight p e τ m j t * pulse (bandWidth p e j) (last p e) t ≤
      futureCost p*rowDecay p j := by
  have hμ := μ_pos p hL (by decide : 0 < 1)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  refine (restore_pulse hL he hj hm τ t).trans ?_
  rw [neg_mul,Real.exp_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_le_rowDecay p hj) (futureCost_pos hL hb).le)
  have hh : 0 < bandWidth p e j*(p.b/(4*e)) := mul_pos (bandWidth_pos hL he hj) (by positivity)
  refine (inv_anti₀ hh ((mul_le_mul_of_nonneg_left hτ (bandWidth_pos hL he hj).le).trans
    (show bandWidth p e j*(last p e-τ) ≤ Real.exp _ from
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))).trans_eq ?_
  unfold bandWidth futureCost
  field_simp; norm_num


def edgeRate (p : Data) (N : ℝ) := 2*N^7 + 2*futureCost p*N^2

theorem edgeRate_pos (hL : 0 < p.L) (hb : 0 < p.b) (hN : 0 < N) : 0 < edgeRate p N := by
  have := futureCost_pos hL hb
  unfold edgeRate; positivity

theorem ColumnGate.restore_edge (g : ColumnGate p l b C M e j H N) (h : CutDomain p l K b C)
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
    (jetEdge_bound g h he hx u hy t)) hw.le).trans ?_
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


end FoldManifolds
