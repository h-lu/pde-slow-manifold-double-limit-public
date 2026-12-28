module
public import Solution.BaseFoot.Link
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residual tolerances shared by both physical observations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}

structure FootBudget (p : Data) (l : ℕ) (b C M N e D₀ a : ℝ) : Prop where
  room : expM p e (-(p.b/2)) ≤ p.r/2
  rank : ∀ r : ℝ, 0 ≤ r → r ≤ expM p e (-(5*p.b)) →
    (1+2*sameCost p l b C M N e D₀)*r ≤ expM p e (-(4*p.b))
  residual : pulseError p e a ≤ 1
  shift : expM p e (-(4*p.b))+2*(expM p e (-p.b)*swingPrice p e) ≤ expM p e (-(p.b/2))

theorem foot_budget (g : ForceJets p l K b C M) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hb : 0 < p.b) (hr : 0 < p.r) (hU : Moderate p U) (hD : D₃ ∈ Ioc 0 (Real.exp (-1)))
    (N : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), FootBudget p l b C M N e (U e) (drive p D₃ e) := by
  have h₁ := (Moderate.const hB 1).plus ((Moderate.const hB 2).mul (hU.same g hB N)) hB
  have h₂ := (Moderate.const hB 1).plus ((Moderate.const hB 2).mul
    (Moderate.swing g.order hB)) hB
  filter_upwards [(expM_limit hπ hB (half_pos hb)).eventually (ge_mem_nhds (half_pos hr)),
    h₁.reserve hB hπ hb,(Moderate.const hB 1).pulse_error g hB hπ hD zero_lt_one,
    h₂.reserve hB hπ (half_pos hb)] with e hr' hx hy hz
  refine ⟨hr',fun _ hr hu => hx (by linarith) hu hr,by simpa using hy,?_⟩
  have hi := hz (a:=p.b/2) (b:=p.b) (by linarith) le_rfl (expM_pos _ _ _).le
  have hh := expM_mono p e (show -(4*p.b) ≤ -p.b by linarith)
  linarith only [hi,hh]

end FoldManifolds

