module
public import Solution.Regularity.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong fast velocity, including the constant coefficient
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y z : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}

def fastPath (Y : Path) (t : ℝ) := (Y t).fst
def slowPath (Y : Path) (t : ℝ) := (Y t).snd
def fastInput (p : Data) (n : ℕ) (e : ℝ) (w : E) := P n (composeX p p.R.f e w)
def fastVelocity (p : Data) (n : ℕ) (e : ℝ) (Y : Path) :=
  diffField (μ p) (fastPath Y) (fastInput p n e ∘ Y)

structure MovingFields (p : Data) (n l : ℕ) (K b C e u r a : ℝ) (Y : Path) : Prop extends
    AgedDriver p n l K b C e e u r a Y where
  parameter : e ≤ 1
  physical : Mild p n e 0 u Y
  clock : ∀ t ∈ Icc 0 u, bMean (Y t) = FoldManifolds.clock p e t

namespace MovingFields
variable (m : MovingFields p n l K b C e u r a Y) (h : ForceJets p l K b C M)
include m

theorem heat_fast :
    Diffusion (μ p) 0 u (fastPath Y) (fastInput p n e ∘ Y) := by
  obtain ⟨H,hH,hh⟩ := m.physical
  exact hH.fast_heat.load_eq (fun _ ht => (hh _ ht).fast.symm)

theorem inclusion (ht : t ∈ Icc (2*a/e) u) : t ∈ Icc 0 u :=
  ⟨(div_nonneg (by linarith [m.age]) m.rate.le).trans ht.1,ht.2⟩

include h

theorem input_rows (ht : t ∈ Icc 0 u) (hs : a ≤ e*t) (j : ℕ) :
    |fastInput p n e (Y t) j| ≤ smoothCost p C (ageCost p l b C a) (l+1)*firstWeights p j := by
  have hp := m.region _ ht
  have hh := (fieldRegion_box hp).smooth_mode h.order h.length h.alg h.budget.scalar.1
    (by push_cast; linarith [h.jets]) (m.fast _ ht hs) (m.smooth h m.age ht hs) j
  rw [fastInput,P_apply,composeX,pack_apply (h.field_reg hp).1]
  split
  · exact hh
  · rw [abs_zero]; exact (abs_nonneg _).trans hh

theorem fast_rows (ht : t ∈ Icc (2*a/e) u) (j : ℕ) :
    |-μ p j*fastPath Y t j + (fastInput p n e ∘ Y) t j| ≤
      (speedCeil p l b C a • firstWeights p) j := by
  let z := a/e
  have hz : 0 < z := div_pos m.age m.rate
  have hz' : z ≤ 2*a/e := div_le_div_of_nonneg_right (by linarith [m.age]) m.rate.le
  have h₁ : z ≤ t := hz'.trans ht.1
  have h₂ : a ≤ e*z := by rw [show e*z = a from mul_div_cancel₀ _ m.rate.ne']
  have h₃ : a ≤ 1*(t-z) := by
    have hi : a ≤ e*(t-z) := by
      rw [mul_sub,show e*z = a from mul_div_cancel₀ _ m.rate.ne']
      linarith only [(div_le_iff₀ m.rate).mp ht.1]
    exact hi.trans (mul_le_mul_of_nonneg_right m.parameter (sub_nonneg.mpr h₁))
  have hi : z ∈ Icc 0 u := ⟨hz.le,h₁.trans ht.2⟩
  have hf : Diffusion (fun j => 1*μ p j) z u (fastPath Y) (fastInput p n e ∘ Y) := by
    simpa only [one_mul] using m.heat_fast.restrict hz.le hi.2 le_rfl
  let N := smoothCost p C (ageCost p l b C a) (l+1)
  have hw : 0 ≤ N := Real.sqrt_nonneg _
  have hh := hf.time_rows h.length m.age one_pos ⟨h₁,ht.2⟩ h₃
    ((m.fast z hi h₂).first h.length j) (mul_nonneg hw (firstWeights_pos h.length j).le)
    (fun s hs => by
      rw [one_mul]
      exact m.input_rows h ⟨hz.le.trans hs.1,hs.2.trans ht.2⟩
        (h₂.trans (mul_le_mul_of_nonneg_left hs.1 m.rate.le)) j)
  simp only [one_mul] at hh
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,speedCeil]
  exact hh.trans_eq (by unfold N; ring)

theorem fast_curve (hu : 2*a/e ≤ u) :
    TimeCurve (2*a/e) u (fastPath Y) (fastVelocity p n e Y) ∧
    ∀ t ∈ Icc (2*a/e) u, ‖fastVelocity p n e Y t‖ ≤ speedCeil p l b C a*‖firstWeights p‖ := by
  have hf := m.heat_fast.restrict (m.inclusion (left_mem_Icc.mpr hu)).1 hu le_rfl
  have hd {t} := m.fast_rows (t := t) h
  obtain ⟨hr,hv⟩ := hf.derivative (fun _ ht => hd ht)
  refine ⟨⟨hf.cont,hv,fun _ ht => hr.derivative ht⟩,fun t ht => ?_⟩
  have hi : 0 ≤ speedCeil p l b C a :=
    add_nonneg (div_pos (h.age_pos m.age) m.age).le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  refine norm_le_of_coords_mul hi (fun j => ?_)
  rw [fastVelocity,Diffusion.diff_apply ht (fun _ ht => hd ht),abs_of_pos (firstWeights_pos h.length j)]
  exact hd ht j

end MovingFields

end FoldManifolds
