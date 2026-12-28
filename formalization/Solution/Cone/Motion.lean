module
public import Solution.Cone.Invariant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Velocity control on every passage close to the reference clock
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
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}

theorem AgedDriver.speed_closed (m : AgedDriver p n l K b C e η u r a Y)
    (h : ForceJets p l K b C M) (ht : t ∈ Icc (2*a/η) u) :
    ‖slowVelocity p n e η Y t-flat (-η)‖ ≤ η*speedBound p l b C a r := by
  rw [slowVelocity,add_sub_cancel_left]
  have hb (s) (hs : s ∈ Icc (2*a/η) u) := m.velocity_rows h hs
  refine (norm_le_of_coords (y := η • speedRows p l b C a r) fun j => ?_).trans_eq ?_
  · rw [waveVelocity,Diffusion.diff_apply ht hb]
    exact (hb t ht j).trans (le_abs_self _)
  rw [norm_smul,Real.norm_of_nonneg m.rate.le]; rfl

theorem MovingFields.linear_speed (m : MovingFields p n l K b C e u r a Y)
    (h : ForceJets p l K b C M) (he : e ≤ p.b) (he' : e ≤ r) (ht : t ∈ Icc (2*a/e) u)
    (hx : |s| ≤ p.d) (hv : |v| ≤ 2*p.b) (hr : ‖Y t-flatPair s v‖ ≤ r) :
    ‖speedLoad h n e Y (fullSpeed p n e Y) t -
      P n (fu p.R (s,v,0) • fastVelocity p n e Y t + fv p.R (s,v,0) • flat (-e))‖ ≤
        speedError p l b C a r*(‖fastVelocity p n e Y t‖+e) :=
  h.speed_error (v₀ := fullSpeed p n e Y t) (m.region _ (m.inclusion ht))
    ⟨m.rate,he⟩ hx hv he' hr (m.speed_closed h ht)

structure Guided (p : Data) (n l : ℕ) (K b C e u r a A δ : ℝ) (B : ℝ → ℝ) (Y : Path) : Prop
    extends MovingFields p n l K b C e u r a Y where
  small_e : e ≤ p.b
  close_e : e ≤ r
  means : ∀ t ∈ Icc 0 u, |aMean (Y t)| ≤ A ∧ |aMean (Y t)| ≤ p.d ∧
    |bMean (Y t)| ≤ p.b ∧ |bMean (Y t)-idealClock B (aMean (Y t))| ≤ δ

namespace Guided
variable (m : Guided p n l K b C e u r a A δ B Y) (h : ForceJets p l K b C M)
  (q : ClockRegion p A L δ B)
include m h q

theorem forcing (ht : t ∈ Icc (2*a/e) u) (hp : 0 < fastVelocity p n e Y t 0) :
    let x := fastVelocity p n e Y t
    let y := speedLoad h n e Y (fullSpeed p n e Y) t;
    -(L*x 0)+4*δ*e-speedError p l b C a r*(‖x‖+e) ≤ y 0 ∧
      ‖Q y‖ ≤ L*‖Q x‖ + speedError p l b C a r*(‖x‖+e) := by
  obtain ⟨ha,ha',hv,hv'⟩ := m.means _ (m.inclusion ht)
  have hi := m.linear_speed h m.small_e m.close_e ht ha' (hv.trans
    (by linarith [h.entry])) ((wave_bound _).trans (m.amplitude _ (m.inclusion ht)))
  have hu := q.slope _ ha _ hv
  have hd := q.down _ ha _ hv hv'
  obtain ⟨h₁,h₂⟩ := split_velocity hi
  dsimp only
  refine ⟨?_,h₂.trans (add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) le_rfl)⟩
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hu).1 hp.le,
    mul_le_mul_of_nonneg_right hd m.rate.le,h₁]

theorem propagate (hc : ConeScale p L δ d c (speedError p l b C a r))
    (hs : 2*a/e ≤ s) (ht : t ∈ Icc s u) (hi : InCone (c*e) d (fastVelocity p n e Y s)) :
    InCone (c*e) d (fastVelocity p n e Y t) := by
  have hu := ht.1.trans ht.2
  have hf := (m.motion h (hs.trans hu)).speed.restrict hs hu le_rfl
  exact hc.propagate m.rate hf hi (fun z hz => m.forcing h q (Icc_subset_Icc_left hs hz)) ht

end Guided

end FoldManifolds
