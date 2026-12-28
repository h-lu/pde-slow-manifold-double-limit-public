module
public import Solution.Regularity.Driver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform control of the fast field on both sides of the singular limit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z : Path} {w : E}

def ageCost (p : Data) (l : ℕ) (b C a : ℝ) := b+(b/a+compositionBound p b C l)

structure AgedDriver (p : Data) (n l : ℕ) (K b C e η u r a : ℝ) (Y : Path) : Prop extends
    SlowDriver p n K b e η u r Y where
  age : 0 < a
  small : r ≤ 1
  fast : ∀ t ∈ Icc 0 u, a ≤ η*t → RowSmooth p (ageCost p l b C a) (Y t).fst

namespace ForceJets
variable (h : ForceJets p l K b C M)
include h

theorem age_pos (ha : 0 < a) : 0 < ageCost p l b C a :=
  add_pos h.budget.1 (add_pos_of_pos_of_nonneg (div_pos h.budget.1 ha) (Real.sqrt_nonneg _))

theorem elliptic_age (ha : 0 < a) (hx : Elliptic p n x y)
    (hw : pt x y ∈ fieldRegion K b 0) : RowSmooth p (ageCost p l b C a) x := by
  have hh : ‖x‖ ≤ b := (fieldRegion_box hw).fst_bound h.alg.1
  have hl := composeX_bound h.order h.length h.alg h.budget.scalar.1.restrict h.jets hw
  intro j
  rw [q,add_mul,one_mul,← abs_of_nonneg (μ_nonneg p j),← abs_mul,hx.2.2.2]
  refine add_le_add ((coord_le _ _).trans hh) (le_trans ?_
    (le_add_of_nonneg_left (div_nonneg h.budget.1.le ha.le)))
  rw [force]
  split
  · simpa only [composeX,pack_apply hx.2.2.1.1] using (coord_le _ j).trans hl
  · rw [abs_zero]; exact (norm_nonneg _).trans hl

theorem aged_physical (ha : 0 < a) (he : e ∈ Ioc 0 1) (hr : r ≤ 1)
    (hy : Mild p n e 0 u Y) (hm : ∀ t ∈ Icc 0 u, Y t ∈ fieldRegion K b e)
    (hw : ∀ t ∈ Icc 0 u, waveSize (Y t) ≤ r) :
    AgedDriver p n l K b C e e u r a Y := by
  refine ⟨SlowDriver.of_physical hy he.1 hm hw,ha,hr,?_⟩
  obtain ⟨F,hF,hg⟩ := hy
  have h₀ (t) (ht : t ∈ Icc 0 u) := (fieldRegion_box (hm t ht)).fst_bound h.alg.1
  have hfast : Diffusion (fun j => 1*μ p j) 0 u (fun t => (Y t).fst) (fun t => (F t).fst) :=
    by simpa only [one_mul] using hF.fast_heat
  intro t ht hs
  refine hfast.smooth h.length ha zero_lt_one ht (by rw [one_mul,sub_zero]
                                                     exact hs.trans (mul_le_of_le_one_left ht.1 he.2))
    (h₀ _ (left_mem_Icc.mpr hF.1)) (h₀ _ ht) (Real.sqrt_nonneg _) ?_
  intro s hi
  have hh := Icc_subset_Icc_right ht.2 hi
  rw [one_mul,(hg _ hh).fast]
  exact (norm_P_le _ _).trans
    (composeX_bound h.order h.length h.alg h.budget.scalar.1.restrict h.jets (hm _ hh))

theorem aged_reduced {k : Critical} {D : Bounds}
    (ha : 0 < a) (hr : r ≤ 1) (hy : Reduced p n D k x)
    (hm : ∀ t ∈ Icc 0 (k.T x), Y t ∈ fieldRegion K b 0)
    (hw : ∀ t ∈ Icc 0 (k.T x), waveSize (Y t) ≤ r)
    (he : ∀ t ∈ Icc 0 (k.T x), Y t = pt (U k (k.red x t)) (k.red x t))
    (hell : ∀ t ∈ Icc 0 (k.T x), Elliptic p n (Y t).fst (Y t).snd) :
    AgedDriver p n l K b C 0 1 (k.T x) r a Y :=
  ⟨SlowDriver.of_reduced hy hm hw he (fun _ ht => h.field_reg (hm _ ht)) h.entry,
    ha,hr,fun _ ht _ => h.elliptic_age ha (hell _ ht) (hm _ ht)⟩

end ForceJets

end FoldManifolds

