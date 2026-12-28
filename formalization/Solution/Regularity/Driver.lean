module
public import Solution.Regularity.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The same smoothing argument for the physical and the reduced slow component
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z : Path} {w : E}

def wavePath (Y : Path) (t : ℝ) := Q (Y t).snd
def feedPath (p : Data) (n : ℕ) (e η : ℝ) (Y : Path) (t : ℝ) :=
  η • waveForce p n p.R.g e (Y t)

structure SlowDriver (p : Data) (n : ℕ) (K b e η u r : ℝ) (Y : Path) : Prop where
  rate : 0 < η
  region : ∀ t ∈ Icc 0 u, Y t ∈ fieldRegion K b e
  amplitude : ∀ t ∈ Icc 0 u, waveSize (Y t) ≤ r
  heat : Diffusion (fun j => η*μ p j) 0 u (wavePath Y) (feedPath p n e η Y)

theorem Diffusion.waves {ν : ℕ → ℝ} (h : Diffusion ν τ u f g) :
    Diffusion ν τ u (Q ∘ f) (Q ∘ g) :=
  h.fluctuation.change_rate (fun _ _ j => by
    by_cases hj : j = 0
    · right; rw [Function.comp_apply,Q_apply,ite_eq_left hj]
    left; rw [ite_eq_right hj])

theorem SlowDriver.of_physical (hy : Mild p n e 0 u Y) (he : 0 < e)
    (hm : ∀ t ∈ Icc 0 u, Y t ∈ fieldRegion K b e)
    (hw : ∀ t ∈ Icc 0 u, waveSize (Y t) ≤ r) :
    SlowDriver p n K b e e u r Y := by
  obtain ⟨F,hF,hg⟩ := hy
  exact ⟨he,hm,hw,hF.slow_heat.waves.load_eq (fun _ ht => (hg _ ht).slow_Q.symm)⟩

theorem SlowDriver.of_reduced {k : Critical} {D : Bounds}
    (h : Reduced p n D k x)
    (hm : ∀ t ∈ Icc 0 (k.T x), Y t ∈ fieldRegion K b 0)
    (hw : ∀ t ∈ Icc 0 (k.T x), waveSize (Y t) ≤ r)
    (he : ∀ t ∈ Icc 0 (k.T x), Y t = pt (U k (k.red x t)) (k.red x t))
    (hreg : ∀ t ∈ Icc 0 (k.T x), Regular p 0 (Y t)) (hb : 0 < p.b) :
    SlowDriver p n K b 0 1 (k.T x) r Y := by
  obtain ⟨ht,_,_,hc,_,_,_,_,H,hH,hh,hheat⟩ := h
  have hv : Diffusion (fun j => 1*μ p j) 0 (k.T x) (fun t => (Y t).snd) H := by
    have hd : EqOn (fun t => (Y t).snd) (k.red x) (Icc 0 (k.T x)) :=
      fun t ht => by dsimp; rw [he _ ht]; rfl
    refine ⟨by linarith,hc.congr hd,hH,fun t hs j => ?_⟩
    rw [one_mul,he t (Ioo_subset_Icc_self hs),pt_snd]
    refine ((hheat j).ode ((coeffCL j).continuous.comp_continuousOn hH) hs).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
    rw [he z hz]; rfl
  refine ⟨one_pos,hm,hw,hv.waves.load_eq (fun t hs => ?_)⟩
  apply eq_of_coords
  intro j
  rw [feedPath,one_smul,waveForce_row (hreg _ hs) (by simp),Function.comp_apply,Q_apply,
    (hh t hs).2.2.2,he _ hs,slow]
  split <;> rfl

namespace SlowDriver
variable (q : SlowDriver p n K b e η u r Y) (h : ForceJets p l K b C M)
include q
theorem value (ht : t ∈ Icc 0 u) : ‖wavePath Y t‖ ≤ r :=
  (wave_slow _).trans (q.amplitude _ ht)

include h
theorem force (ht : t ∈ Icc 0 u) :
    ‖feedPath p n e η Y t‖ ≤ η*(compositionLip p b C l*r) := by
  rw [feedPath,norm_smul,Real.norm_of_nonneg q.rate.le]
  exact mul_le_mul_of_nonneg_left ((h.wave_load h.budget.scalar.2 (q.region _ ht) _).trans
    (mul_le_mul_of_nonneg_left (q.amplitude _ ht) (compositionLip_nonneg _ _ _ _))) q.rate.le

theorem smooth (ha : 0 < a) (ht : t ∈ Icc 0 u) (hs : a ≤ η*t) :
    RowSmooth p (b+(b/a+compositionBound p b C l)) (Y t).snd := by
  have hh (s) (hi : s ∈ Icc 0 u) : ‖wavePath Y s‖ ≤ b :=
    (norm_Q_le _).trans ((fieldRegion_box (q.region _ hi)).snd_bound h.alg.1)
  have hf (s) (hi : s ∈ Icc 0 t) : ‖feedPath p n e η Y s‖ ≤ η*compositionBound p b C l := by
    rw [feedPath,norm_smul,Real.norm_of_nonneg q.rate.le]
    apply mul_le_mul_of_nonneg_left _ q.rate.le
    exact (norm_Q_le _).trans ((norm_P_le _ _).trans (composeX_bound h.order h.length h.alg
      h.budget.scalar.2.restrict h.jets (q.region _ (Icc_subset_Icc_right ht.2 hi))))
  have hi := q.heat.smooth h.length ha q.rate ht (by simpa using hs)
    (hh _ (left_mem_Icc.mpr q.heat.order)) (hh _ ht) (Real.sqrt_nonneg _) hf
  intro j
  by_cases hj : j = 0
  · rw [hj,q_zero,one_mul]
    exact ((coord_le _ _).trans ((fieldRegion_box (q.region _ ht)).snd_bound h.alg.1)).trans
      (le_add_of_nonneg_right (add_nonneg (div_nonneg h.budget.1.le ha.le) (Real.sqrt_nonneg _)))
  simpa only [wavePath,Q_apply,ite_eq_right hj] using! hi j

end SlowDriver

end FoldManifolds
