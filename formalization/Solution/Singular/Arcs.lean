module
public import Solution.Singular.Outgoing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orientation-preserving matching to the entire prescribed singular arc
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {f₀ f₁ : ℝ → X}
variable {h₀ : FrozenPlan p K} {h : BranchPlan h₀} {U₀ V₀ d₀ B₀ E₀ Q₀ : ℝ}
variable {w₀ w₁ : W} {k₀ : Critical} {δ₀ : ℝ}

def ArcPairing (A : ℝ) (f g : Arc) : Prop :=
  ∃ π : unitInterval ≃ₜ unitInterval, StrictMono π ∧ ∀ s, ‖f s-g (π s)‖ ≤ A

theorem ArcPairing.ordered_le {f g : Arc} (hh : ArcPairing A f g) (hs : s ≤ p.h) :
    ordered p s f g ≤ A := by
  obtain ⟨π,hπ,h⟩ := hh
  refine FoldManifolds.ordered_le hπ (fun v => ?_)
  rw [← obs_sub p hs]
  exact (norm_obs_le _ hs _).trans (h _)

theorem TimeChange.to_pairing {g : Arc} (h : TimeChange 0 1 0 t φ) (ht : 0 < t)
    (hb : ∀ x : unitInterval, ‖Y (φ x)-g x‖ ≤ A) : ArcPairing A (timedArc Y t) g := by
  have hi : TimeChange 0 1 0 t (fun x => x*t) := by simpa using TimeChange.zero one_pos ht
  obtain ⟨ψ,hψ,he⟩ := h.inverse
  have hh := hi.comp hψ
  refine ⟨hh.iso.toHomeomorph,hh.iso.strictMono,fun s => ?_⟩
  have ht₁ := hb (hh.iso s)
  rw [hh.iso_val,Function.comp_apply,he _ (hi.maps s.2)] at ht₁
  exact ht₁

theorem CoupledRun.pairing (m₀ : CoupledRun z a r D₀ ι R c A e n w₀ Y Z t u T)
    (hδ : A*delay p e ≤ z.c*a) :
    ArcPairing (z.arcPrice A c*delay p e) (timedArc Y t) (singularArc p (q.κ n) w₀) := by
  obtain ⟨τ,hτ,ψ,hψ,hv,φ,hφ,hb⟩ := m₀.inwards hδ
  have h₁ := TimeChange.zero (show (0:ℝ) < 1/2 by norm_num)
    (div_pos m₀.branch.positive m₀.step)
  have h₂ := m₀.red_change.order'
  have h₃ := m₀.branch.end_below
  have h₄ := hψ.restrict ⟨h₂,h₃.le⟩ (right_mem_Icc.mpr h₃.le)
  rw [hψ.right] at h₄
  have h₅ := outMean_change h₃
  obtain ⟨χ,hχ,hl,hr⟩ := (h₁.comp hφ).splice (h₅.comp h₄)
  refine hχ.to_pairing (m₀.flight.positive_start.trans_le m₀.flight.third) (fun x => ?_)
  rcases le_total x.val (1/2) with hx|hx
  · have hi : x.val ∈ Icc 0 (1/2) := ⟨x.property.1,hx⟩
    rw [hl hi,Function.comp_apply,m₀.branch.in_arc hx]
    have hh := hb _ (h₁.maps hi)
    have he := m₀.step
    rwa [show e*(x.val/(1/2)*(T/e)) = 2*x.val*T by field_simp] at hh
  · have hi : x.val ∈ Icc (1/2) 1 := ⟨hx,x.property.2⟩
    rw [hr hi,Function.comp_apply,m₀.branch.out_arc hx]
    have hj := h₅.maps hi
    obtain ⟨ha,hw⟩ := m₀.branch.out_state hj.1
    have hk := Icc_subset_Icc_left h₂ hj
    refine (m₀.paired (Icc_subset_Icc hτ.1 m₀.flight.exit.2.le (hψ.maps hk))
      (right_mem_Icc.mpr (m₀.six.1.trans m₀.six.2)) hw ((hv _ hk).trans ha.symm)).trans ?_
    exact mul_le_mul_of_nonneg_right m₀.prices.2.2 m₀.positive.le

end FoldManifolds
