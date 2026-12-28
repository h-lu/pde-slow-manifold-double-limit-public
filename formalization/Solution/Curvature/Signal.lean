module
public import Solution.Curvature.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scale-independent curvature test on three fields
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {j n k l i m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y x' y' : X} {F : Scalar} {Y Z : Path} {w w' v₀ v₁ : E}
  {φ ψ χ : ℝ → ℝ} {Δ T h₀ D₃ H₁ D₄ α β γ ξ B₀ C₀ E₀ R₀ R₁ : ℝ}
  {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {w₀ w₁ w₂ : W}
  {S : Family} {m₀ : Frame} {k₀ : Critical}

def oscillating (x y : X) (j : ℕ) (d σ : ℝ) := pt x (y+(σ*d) • axis j)

def perturbation (p : Data) (x y : X) (j : ℕ) (d σ : ℝ) :=
  atField p p.R.f 0 (oscillating x y j d σ)

def curvature (p : Data) (x y : X) := atField p (verticalSecond p.R.f) 0 (pt x y)

def signal (p : Data) (x y : X) (j : ℕ) (d : ℝ) :=
  gapFunction (perturbation p x y j d 1) (perturbation p x y j d (3/4))
    (perturbation p x y j d (1/2))

def crest (p : Data) (j : ℕ) (d : ℝ) := d*waveWeight p j

theorem crest_pos (p : Data) (j : ℕ) (hd : 0 < d) : 0 < crest p j d :=
  mul_pos hd (waveWeight_pos p j)

theorem crest_le (hh : 1/2 < p.h) (j : ℕ) (hd : 0 ≤ d) : crest p j d ≤ d :=
  mul_le_of_le_one_right hd (Real.rpow_le_one_of_one_le_of_nonpos (one_le_q _ _) (by linarith))

theorem oscillating_values (hh : 1/2 < p.h) (hL : 0 < p.L)
    (x y : X) (j : ℕ) (d σ s : ℝ) :
    values p 0 (oscillating x y j d σ) s =
      (field p x s,field p y s+σ*(crest p j d*basis p j s),0) := by
  simp only [values,oscillating,pt_fst,pt_snd,field_add p hh hL,field_smul p hh hL,
    field_axis,crest]
  congr 2
  ring

theorem ForceJets.curve_budget (m : ForceJets p l K b C M) :
    ScalarBudget l b C (verticalSecond p.R.f) :=
  (m.extra.scalar.1.partial norm_eV).partial norm_eV

theorem ForceJets.curve_cont (m : ForceJets p l K b C M) (hx : pt x y ∈ fieldRegion K b 0) :
    Continuous (curvature p x y) :=
  (fieldRegion_box hx).continuous m.alg m.order m.length m.curve_budget

theorem ForceJets.sample_cont (m : ForceJets p l K b C M)
    (hx : oscillating x y j d σ ∈ fieldRegion K b 0) :
    Continuous (perturbation p x y j d σ) :=
  (fieldRegion_box hx).continuous m.alg m.order m.length m.budget.scalar.1

theorem signal_point (m : ForceJets p l K b C M) (hd : 0 < d)
    (hx : pt x y ∈ fieldRegion K b 0)
    (hw : ∀ σ ∈ Icc (1/2) 1, oscillating x' y j d σ ∈ fieldRegion K b 0)
    (hh : K*‖x'-x‖ ≤ r) (hr : 2*d ≤ r) (s : ℝ) :
    |signal p x' y j d s - (crest p j d^2/16)*(curvature p x y s*basis p j s^2)| ≤
      crest p j d^2*(C*r) := by
  let A := crest p j d*basis p j s
  have hi (σ) (hσ : σ ∈ Icc (1/2) 1) :
      (field p x' s, field p y s+σ*A,(0:ℝ)) ∈ closedBall (0:BoxPoint) b := by
    rw [show (field p x' s, field p y s+σ*A,(0:ℝ)) = _ from
      (oscillating_values m.order m.length x' y j d σ s).symm]
    exact (fieldRegion_box (hw _ hσ)).mem m.alg _
  obtain ⟨σ,hσ,hg⟩ := vertical_gap (fun t ht => (m.budget.scalar.1.2 _ (hi t ht)).1)
  have h₁ : |A| ≤ 2*crest p j d := by
    unfold A
    rw [abs_mul,abs_of_pos (crest_pos p j hd),mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_basis_le p j s) (crest_pos p j hd).le
  have h₂ := (mul_le_mul_of_nonneg_left (crest_le m.order j hd.le) (by norm_num : (0:ℝ) ≤ 2)).trans hr
  have hv : ‖(field p x' s, field p y s+σ*A,(0:ℝ))-values p 0 (pt x y) s‖ ≤ r := by
    simp only [values,pt_fst,pt_snd,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
      add_sub_cancel_left,sub_self,norm_zero,Real.norm_eq_abs,max_le_iff]
    refine ⟨?_,?_,(abs_nonneg _).trans (h₁.trans h₂)⟩
    · rw [← field_sub p m.order m.length]; exact (m.alg.2.1 _ _).trans hh
    rw [abs_mul,abs_of_nonneg (by linarith [hσ.1] : 0 ≤ σ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ.2).trans (h₁.trans h₂)
  have hl : 1 ≤ l := by
    have := m.jets; have := m.order
    by_contra! h; have : l = 0 := by omega
    subst l; norm_num at *; linarith
  have ht := (m.curve_budget.lipschitz hl (hi σ hσ) ((fieldRegion_box hx).mem m.alg s)).trans
    (mul_le_mul_of_nonneg_left hv m.curve_budget.1)
  have he : signal p x' y j d s =
      A^2*verticalSecond p.R.f (field p x' s,field p y s+σ*A,0)/16 := by
    change secondGap (p.R.f (values p 0 (oscillating x' y j d 1) s))
      (p.R.f (values p 0 (oscillating x' y j d (3/4)) s))
      (p.R.f (values p 0 (oscillating x' y j d (1/2)) s)) = _
    simp only [oscillating_values m.order m.length]
    exact hg
  rw [he,show A^2 = crest p j d^2 * basis p j s^2 from mul_pow _ _ _]
  have hk : basis p j s^2 ≤ 16 := by nlinarith [abs_le.mp (abs_basis_le p j s)]
  rw [show ∀ u v : ℝ, crest p j d^2*basis p j s^2*u/16-
    crest p j d^2/16*(v*basis p j s^2) = crest p j d^2*(basis p j s^2/16*(u-v)) by
      intros; ring,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ basis p j s^2/16)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ht

end FoldManifolds

