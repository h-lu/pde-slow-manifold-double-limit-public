module
public import Solution.RankMargin.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single positive slack and a single regularity order for the whole sequence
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

variable {σ θ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}

structure RankSlack (p : Data) (θ σ : ℝ) (d : ℕ) (e : ℝ) (n : ℕ) : Prop where
  block : inputBlock p*J p e ≤ n
  regular : (θ+10*σ)*FoldManifolds.M p e ≤ (d:ℝ)*Real.log (n:ℝ)
  labels : p.R.g = 0 ∨ (θ+10*σ)*FoldManifolds.M p e ≤ (2*p.h+2)*Real.log (n:ℝ)

theorem Joint.margin (h : Joint ε ν₀) (hπ : p.L = Real.pi) (hB : 1 ≤ p.B)
    (hh : 1/2 < p.h) (hθ : 0 ≤ θ) (hc : 0 < c)
    (hs : StrictRank p ε ν₀ θ ∨ (p.R.g = 0 ∧ Above (ratio p ε ν₀) 0)) :
    ∃ d : ℕ, ∃ σ > 0, 3*σ ≤ 2*c ∧ ∀ᶠ j in atTop, RankSlack p θ σ d (ε j) (ν₀ j) := by
  have hx := rank_positive hh hθ hs
  have h₁ := h.above_block hπ hB hx
  obtain ⟨a,ha,hd⟩ := hx
  obtain ⟨d,hd'⟩ := exists_nat_gt ((θ+1)/a)
  have hj : θ+1 < (d:ℝ)*a := (div_lt_iff₀ ha).mp hd'
  obtain ⟨η,hη,he⟩ : ∃ η > 0, ∀ᶠ j in atTop, p.R.g = 0 ∨
      θ+η ≤ (2*p.h+2)*ratio p ε ν₀ j := by
    rcases hs with ⟨η,hη,hi⟩|hs
    · exact ⟨η,hη,hi.mono fun _ h => Or.inr h⟩
    exact ⟨1,one_pos,Eventually.of_forall fun _ => Or.inl hs.1⟩
  let σ := min 1 (min η c)/10
  have hs₁ : 10*σ ≤ 1 := by unfold σ; linarith [min_le_left 1 (min η c)]
  have hs₂ : 10*σ ≤ η := by unfold σ; linarith [(min_le_right 1 (min η c)).trans (min_le_left _ _)]
  have hs₃ : 10*σ ≤ c := by unfold σ; linarith [(min_le_right 1 (min η c)).trans (min_le_right _ _)]
  refine ⟨d,σ,by unfold σ; positivity,by linarith,?_⟩
  filter_upwards [h₁,hd,he,((M_tendsto hπ (zero_lt_one.trans_le hB)).comp h.2.1).eventually
    (eventually_gt_atTop 0)] with j hn hm hs hp
  have ht (x : ℝ) (hy : θ+10*σ ≤ x*ratio p ε ν₀ j) :
      (θ+10*σ)*FoldManifolds.M p (ε j) ≤ x*Real.log (ν₀ j:ℝ) := by
    rw [ratio,← mul_div_assoc x] at hy
    exact (le_div_iff₀ hp).mp hy
  rw [zero_add] at hm
  refine ⟨hn,ht _ ((add_le_add_right hs₁ θ).trans (hj.le.trans
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)))),?_⟩
  exact hs.imp_right (fun hu => ht _ ((add_le_add_right hs₂ θ).trans hu))

end FoldManifolds
