module
public import Solution.CenterMap.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The actual finite chart on the closed ball of starting labels
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

def coreBall (p : Data) (e R : ℝ) : Set W :=
  {c | low p e c = c ∧ ‖c‖ ≤ R}

def rowSlope (n : ℕ) (m₀ : Frame) (c v : W) :=
  fderiv ℝ (duration n m₀.τ) c v

def lastField (p : Data) (n : ℕ) (e : ℝ) (m₀ : Frame) (c : W) :=
  starterMap p n e m₀ (par (duration n m₀.τ c) c)

def recalled (p : Data) (n m : ℕ) (e : ℝ) (m₀ : Frame) (c : W) :=
  pullHeat p e m (duration n m₀.τ c) (lastField p n e m₀ c).snd

structure CenterChart (p : Data) (d₀ n m : ℕ) (K b C M δ N e a H u R A : ℝ)
    (φ : ℝ → ℝ) (κ₀ : Critical) (m₀ : Frame) : Prop where
  root : AtRoot p d₀ n K b C M δ N e H φ κ₀ m₀
  observed : ObservedStart p n e φ κ₀ m₀
  passage : LocalPassage p n e u m₀
  transverse : 0 < u
  quad : QuadStep p e R A
  init : |φ (past p e)|+3*R-past p e < A
  box : SlowBox p e a
  rank : J p e ≤ n
  cut : MiddleCut p e m
  radius : R < p.r

namespace CenterChart
variable (g : CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀)
include g

theorem small : 0 < p.r := g.quad.posR.trans g.radius

theorem on_step (ht : t ∈ Icc 0 (horizon p e)) : t ∈ Ioo (past p e) (last p e) := by
  refine ⟨(past_bounds p g.quad.hh e).2.trans_le ht.1,ht.2.trans_lt ?_⟩
  rw [horizon,last,div_lt_div_iff₀ (by linarith [g.quad.he.1]) g.quad.he.1]
  nlinarith only [mul_pos g.quad.sections.1 g.quad.he.1]

theorem room (hl : low p e c = c) (hr : ‖c‖ < p.r) : c ∈ ballN n (2*p.r) :=
  ⟨clip_low g.rank hl,by linarith [g.small]⟩

theorem active (hl : low p e c = c) : activeLow p n e c = c := by
  rw [activeLow_apply,clip_low g.rank hl,hl]

theorem fixed_value (hl : low p e c = c) (hr : ‖c‖ < p.r)
    (ht : t ∈ Icc 0 (horizon p e)) :
    m₀.ψ (par t c) = starterMap p n e m₀ (par t c) + meanPath p e t :=
  g.observed.value ht (g.room hl hr) hl

theorem start_value (hl : low p e c = c) (hr : ‖c‖ < p.r)
    (ht : t ∈ Icc 0 (horizon p e)) :
    starterMap p n e m₀ (par t c) = rootPath p n e φ κ₀ c t := by
  rw [g.root.starter_value (Ioo_subset_Icc_self (g.on_step ht)) (g.room hl hr).2,g.active hl]
  rfl

theorem first (hl : low p e c = c) (hr : ‖c‖ < p.r) :
    First (fun t => aMean (starterMap p n e m₀ (par t c))) 0 (m₀.τ c) p.ρ := by
  have hw : c ∈ ballN n p.r := ⟨clip_low g.rank hl,hr⟩
  have hi := (g.passage.2.2.2.1 c hw).2.2.2.2.2.1
  refine hi.congr_on ?_
  intro t ht
  dsimp only
  rw [g.fixed_value hl hr (Icc_subset_Icc_right (g.passage.time hw).2.le ht)]
  simp [aMean,meanPath]

end CenterChart

end FoldManifolds
