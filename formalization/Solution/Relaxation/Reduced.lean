module
public import Solution.Relaxation.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slow evolution and elliptic identities on the incoming arc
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
variable {ν : ℕ → ℝ} {φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {g₀ : ℝ → ℕ → W → W}
variable {V₀ L₀ F₀ B B₁ B₂ H₂ R₂ R₃ Λ₀ : ℝ} {f₀ f₁ g₁ : ℝ → X}

def slowInput (p : Data) (n : ℕ) (e : ℝ) (x : E) := flat (-1) + waveForce p n p.R.g e x

theorem slowInput_row (hw : Regular p e w) (n j : ℕ) :
    slowInput p n e w j = slow p n e w j := by
  rw [slowInput,lp.coeFn_add,Pi.add_apply,waveForce_row hw (by simp),flat_apply,slow]
  split <;> simp

theorem ForceJets.slow_input (h : ForceJets p l K b C M) (hw : w ∈ fieldRegion K b e) (n : ℕ) :
    ‖slowInput p n e w‖ ≤ 1+compositionBound p b C l := by
  refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
  exact (norm_Q_le _).trans ((norm_P_le _ _).trans
    (composeX_bound h.order h.length h.alg h.budget.scalar.2.restrict h.jets hw))

theorem Mild.slow_input (h : Mild p n e 0 u Y) :
    Diffusion (fun j => e*μ p j) 0 u (slowPath Y) (fun t => e • slowInput p n e (Y t)) := by
  obtain ⟨F,hF,hh⟩ := h
  apply hF.slow_heat.load_eq
  intro t ht
  apply eq_of_coords
  intro j
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,slowInput_row (hh _ ht).1,(hh _ ht).2 j |>.2]

def incoming (k : Critical) (w : W) : Path := fun t => pt (U k (k.red w t)) (k.red w t)

structure ReducedMotion (p : Data) (n : ℕ) (K b u : ℝ) (Y : Path) : Prop where
  continuous : ContinuousOn Y (Icc 0 u)
  region : ∀ t ∈ Icc 0 u, Y t ∈ fieldRegion K b 0
  elliptic : ∀ t ∈ Icc 0 u, Elliptic p n (Y t).fst (Y t).snd
  heat : Diffusion (μ p) 0 u (slowPath Y) (slowInput p n 0 ∘ Y)

theorem Reduced.motion {d : Bounds} {k : Critical} (h : Reduced p n d k w₀)
    (hb : 0 < p.b)
    (hr : ∀ t ∈ Icc 0 (k.T w₀), incoming k w₀ t ∈ fieldRegion K b 0)
    (he : ∀ t ∈ Icc 0 (k.T w₀), Elliptic p n (U k (k.red w₀ t)) (k.red w₀ t)) :
    ReducedMotion p n K b (k.T w₀) (incoming k w₀) := by
  obtain ⟨ht,_,_,hv,hu,_,_,_,F,hF,hg,hj⟩ := h
  refine ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous.comp_continuousOn
    (hu.prodMk hv),hr,he,?_⟩
  have hh : Diffusion (μ p) 0 (k.T w₀) (k.red w₀) F :=
    ⟨by linarith,hv,hF,fun _ hx j => (hj j).ode ((coeffCL j).continuous.comp_continuousOn hF) hx⟩
  exact hh.load_eq (fun _ hx => eq_of_coords fun j =>
    (slowInput_row (he _ hx).2.2.1 _ j).trans ((hg _ hx).2.2.2 j).symm)

def retime (e : ℝ) (Y : Path) : Path := fun t => Y (e*t)

theorem retime_mem (he : 0 < e) (hT : e*T ≤ u) (ht : t ∈ Icc 0 T) :
    e*t ∈ Icc 0 u :=
  ⟨mul_nonneg he.le ht.1,(mul_le_mul_of_nonneg_left ht.2 he.le).trans hT⟩

namespace ReducedMotion
variable (m : ReducedMotion p n K b u Z)
include m

theorem scaled (he : 0 < e) (ht : 0 ≤ T) (hT : e*T ≤ u) :
    Diffusion (fun j => e*μ p j) 0 T (slowPath (retime e Z))
      (fun t => e • slowInput p n 0 (retime e Z t)) := by
  have hf : ContinuousOn (fun t => e*t) (Icc (0:ℝ) T) := by fun_prop
  have hg : MapsTo (fun t => e*t) (Icc 0 T) (Icc 0 u) := fun _ hh => retime_mem he hT hh
  refine ⟨ht,m.heat.cont.comp hf hg,(continuousOn_const (c := e)).smul (m.heat.load.comp hf hg),?_⟩
  intro t hs j
  have hh := m.heat.ode (e*t) ⟨mul_pos he hs.1,(mul_lt_mul_of_pos_left hs.2 he).trans_le hT⟩ j
  have hi := hh.comp t ((hasDerivAt_id' t).const_mul e)
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,slowPath,retime]
  convert hi using 1
  · rfl
  dsimp only [Function.comp_apply,slowPath]
  ring

theorem retimed_cont (he : 0 < e) (hT : e*T ≤ u) :
    ContinuousOn (retime e Z) (Icc 0 T) :=
  m.continuous.comp (f := fun t => e*t) (by fun_prop) (fun _ hh => retime_mem he hT hh)

theorem fast_eq (ht : t ∈ Icc 0 u) (j : ℕ) : fastInput p n 0 (Z t) j = μ p j * (Z t).fst j := by
  have he := m.elliptic _ ht
  rw [fastInput,P_apply,composeX,pack_apply (show Memℓp (mode p p.R.f 0 (Z t)) 2 from he.2.2.1.1),he.2.2.2]
  rfl

end ReducedMotion


end FoldManifolds
