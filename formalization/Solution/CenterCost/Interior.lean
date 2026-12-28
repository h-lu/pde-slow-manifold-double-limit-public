module
public import Solution.CenterCost.Prices
public import Solution.LiftBounds.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Locating a genuine interior minimum and recording its endpoint inequality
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

structure Located (p : Data) (d₀ n m : ℕ) (K b C M δ N e a H u R A : ℝ)
    (φ : ℝ → ℝ) (κ₀ : Critical) (m₀ : Frame) (c : W) : Prop extends
    CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ where
  site : c ∈ coreBall p e R
  load : fieldLeak p a ≤ 1
  critical : ∀ v, low p e v = v →
    e^2*|quadFast p n e φ κ₀ c v (m₀.τ c) 0| ≤
      4*Real.exp (A₀*(m₀.τ c-past p e))*‖P m (quadSlow p n e φ κ₀ c v (m₀.τ c))‖

theorem CenterChart.locate (g : CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀)
    (hs : entryLoss p*R ≤ 1/24) (hf : CenterCosts p e a R η)
    (h₀ : ‖c₀‖ ≤ R/4) (hv : P m (ext c₀) = ext c₀) (hη : η ∈ Ioc 0 (R/8)) :
    ∃ c, Located p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c ∧
      ‖P m (ext c) - ext c₀‖ ≤ 2*η := by
  obtain ⟨c,hc,hm⟩ := g.minimize c₀
  have h₁ : clip m c₀ = c₀ := by rw [clip,hv,tail_ext]
  have hb : c₀ ∈ coreBall p e R :=
    ⟨clip_nested (by have := g.cut.index; omega) g.cut.sub h₁,by linarith [g.quad.posR]⟩
  have hg : CenterMin p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀ c c₀ := ⟨g,hc,hm,hb,hv⟩
  have ht := hg.fit h₀ hη hf.close hf.recover hf.absorb
  exact ⟨c,⟨g,hc,hf.load,fun _ hv => ht.normal (ht.inside hs hf) hv⟩,
    (hg.near hη.1 hf.close hf.recover).2⟩

theorem MiddleCut.omits (h : MiddleCut p e m) (v : W) :
    P m (ext (v-low p e v)) = 0 := by
  rw [← high,high_eq,P_sub]
  have hh : P m (P (J p e) (ext v)) = P m (ext v) := by
    apply eq_of_coords
    intro j
    rw [P_apply,P_apply,P_apply]
    split
    · rename_i hj
      rw [ite_eq_left (show keeps (J p e) j from .inr (((h.keeps_iff _).mp hj).trans_le h.sub))]
    · rfl
  rw [hh,sub_self]

end FoldManifolds

