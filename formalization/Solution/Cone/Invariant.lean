module
public import Solution.Cone.Loads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preservation of a prescribed velocity cone on the slow-time strip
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
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

structure ConeScale (p : Data) (L δ d c R : ℝ) : Prop where
  pos : 0 < L
  gap : 5*L < μ p 1
  down : 0 < δ
  width : d ∈ Ioc 0 1
  speed : 0 < c
  lower : 2*L*c ≤ δ
  nn : 0 ≤ R
  small : R ≤ L*d/2
  fine : R ≤ d*δ

theorem ConeScale.balance (h : ConeScale p L δ d c R) (he : 0 < e)
    (hx : c*e ≤ x 0) (hw : ‖Q x‖ ≤ d*x 0)
    (hf : -(L*x 0)+4*δ*e-R*(‖x‖+e) ≤ y 0)
    (hg : ‖Q y‖ ≤ L*‖Q x‖ + R*(‖x‖+e)) :
    0 ≤ 2*L*(x 0-c*e)+y 0 ∧ ‖Q y‖ ≤ μ p 1*(d*x 0)+d*y 0 := by
  have hh := (mul_pos h.speed he).le.trans hx
  have hx' : ‖x‖ ≤ 2*x 0 := by
    have hi := split_norm x
    rw [abs_of_nonneg hh] at hi
    linarith [mul_le_of_le_one_left hh h.width.2]
  have h₁ : R*(‖x‖+e) ≤ L*d*x 0+d*δ*e := by
    linarith only [mul_le_mul_of_nonneg_left hx' h.nn,mul_le_mul_of_nonneg_right h.small hh,
      mul_le_mul_of_nonneg_right h.fine he.le]
  have h₂ : -2*L*x 0+3*δ*e ≤ y 0 := by
    linarith only [hf,h₁,mul_le_of_le_one_left (mul_nonneg h.pos.le hh) h.width.2,
      mul_le_of_le_one_left (mul_pos h.down he).le h.width.2]
  refine ⟨by linarith only [h₂,mul_le_mul_of_nonneg_right h.lower he.le,mul_pos h.down he],?_⟩
  linarith only [mul_le_mul_of_nonneg_left hw h.pos.le,mul_le_mul_of_nonneg_left h₂ h.width.1.le,
    mul_le_mul_of_nonneg_right h.gap.le (mul_nonneg h.width.1.le hh),
    hg,h₁,mul_nonneg (mul_pos h.pos h.width.1).le hh,mul_pos h.width.1 (mul_pos h.down he)]

theorem Diffusion.mean (h : Diffusion (μ p) τ u f g) :
    TimeCurve τ u (fun s => f s 0) (fun s => g s 0) :=
  ⟨(coeffCL 0).continuous.comp_continuousOn h.cont,(coeffCL 0).continuous.comp_continuousOn h.load,
    fun s hs => by simpa only [μ_zero,neg_zero,zero_mul,zero_add] using h.ode s hs 0⟩

def InCone (c d : ℝ) (x : X) := c < x 0 ∧ ‖Q x‖ < d*x 0

theorem ConeScale.propagate (h : ConeScale p L δ d c R) (he : 0 < e)
    (hf : Diffusion (μ p) τ u f g)
    (hi : InCone (c*e) d (f τ))
    (h₁ : ∀ t ∈ Icc τ u, 0 < f t 0 →
      -(L*f t 0)+4*δ*e-R*(‖f t‖+e) ≤ g t 0 ∧
      ‖Q (g t)‖ ≤ L*‖Q (f t)‖ + R*(‖f t‖+e)) (ht : t ∈ Icc τ u) :
    InCone (c*e) d (f t) := by
  refine cone_propagation (b := 2*L) (d := d) hf.fluctuation (μ_nonneg p 1)
    (fun j => ?_) hf.mean hi.1 hi.2 (fun s hs hc hq => ?_) ht
  · split
    · exact le_rfl
    · exact μ_mono _ (by omega)
  · obtain ⟨ha,hb⟩ := h₁ _ hs ((mul_pos h.speed he).trans_le hc)
    exact h.balance he hc hq ha hb

theorem ClockRegion.cone (q : ClockRegion p A L δ B) (h : ForceJets p l K b C M)
    (ha : 0 < a) (hd : d ∈ Ioc 0 1) (hc : 0 < c) (hl : 2*L*c ≤ δ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ConeScale p L δ d c (speedError p l b C a r) := by
  have hh := h.speed_error_limit ha
  filter_upwards [self_mem_nhdsWithin, (hh.eventually (eventually_le_nhds
    (lt_min (half_pos (mul_pos q.rate hd.1)) (mul_pos hd.1 q.positive)))).filter_mono
      nhdsWithin_le_nhds] with r hr hi
  exact ⟨q.rate,q.gap,q.positive,hd,hc,hl,h.speed_error_nn (le_of_lt hr),
    (le_min_iff.mp hi).1,(le_min_iff.mp hi).2⟩

end FoldManifolds
