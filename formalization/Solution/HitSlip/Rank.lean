module
public import Solution.HitSlip.Fields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical error at one common late time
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
variable {θ s₀ s₁ s₂ s₃ : ℝ} {c₃ : ℝ}

def lateDistance (p : Data) (l : ℕ) (b C M N e D₀ c D₁ : ℝ) :=
  4*(cooling p e c*p.r) + sameCost p l b C M N e D₀ * D₁

theorem HeatFamily.label_pair (h : HeatFamily p l K b C M δ N e H S) (hp : PassageFamily p K S)
    (he : e ∈ Ioc 0 S.ε₀) (hn : J p e ≤ n)
    (hρ : 0 < p.ρ) (hw : ‖w₀‖ ≤ p.r/4) :
    MatchedLabels p n e (foot p S e n w₀) (foot p S e pde w₀) := by
  have hf := hp.foot_lt he (h.data n).data.root.radius hρ hw
  exact ⟨hn,hf n,hf pde,low_idem _ _ _,low_idem _ _ _⟩

theorem HeatFamily.fields (h : HeatFamily p l K b C M δ N e H S) (hp : PassageFamily p K S)
    (he : e ∈ Ioc 0 S.ε₀) (hn : J p e ≤ n) (hr : HighRank p (d*2) U)
    (hρ : 0 < p.ρ) (hw : ‖w₀‖ ≤ p.r/4) (hq : ∀ j, LabelControl p j e (S.m e j))
    (ht : t ∈ Icc 0 (horizon p e)) (hl : 4*c/e ≤ t) :
    ‖launchPath n (S.m e n) w₀ t - launchPath pde (S.m e pde) w₀ t‖ ≤
      lateDistance p l b C M N e (U e) c (inputDefect p S d e n w₀) := by
  let g := (h.data n).data
  have hi (j) := hp.to_low g.force g.root.radius hρ he g.launch.small (hq j) hw ht hl
  have hh := g.same_value (h.data n).entrance (h.data pde).entrance
    (h.label_pair hp he hn hρ hw) hr (observation_mem g.force.order g.force.entry he.1 ht)
  let f := fun j => meanPath p e t + rootPath p j e (S.A e) (S.crit j) (foot p S e j w₀) t
  have hb : ‖f n-f pde‖ ≤ sameCost p l b C M N e (U e) * inputDefect p S d e n w₀ := by
    simpa only [f,add_sub_add_left_eq_sub,inputDefect] using hh
  have hz := hi pde
  rw [norm_sub_rev] at hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f n) _).trans
    ((add_le_add (hi n) ((norm_sub_le_norm_sub_add_norm_sub _ (f pde) _).trans
      (add_le_add hb hz))).trans_eq (by unfold lateDistance; ring))

end FoldManifolds

