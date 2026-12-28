module
public import Solution.Inlet.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided rates and both iterated limits from two separation tests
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
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}

theorem two_scale_lower (hc : 0 < c) (hC : 0 < C) (h₁ : 0 < c₁)
    (hx : c*b ≤ d) (hz : c₁*a ≤ C*b+d) :
    (c*c₁/(c+C+c₁))*(a+b) ≤ d := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hz hc.le,
    mul_le_mul_of_nonneg_left hx (add_pos hC h₁).le]

theorem SeparatedFamily.rates (h : SeparatedFamily p K S c₁ c₂) (hs : s ∈ Icc (-p.h) p.h)
    (m : UpperComparison p S s c C) : Rates p S s := by
  let d := min (min c c₁) (min c₂ (c*c₁/(c+C+c₁)))
  have h₀ : 0 < d := lt_min (lt_min m.pos h.price) (lt_min h.top
    (div_pos (mul_pos m.pos h.price) (add_pos (add_pos m.pos m.large) h.price)))
  have h₁ : d ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : d ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : d ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : d ≤ c*c₁/(c+C+c₁) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,h₀,C,m.large,fun e he i => ?_⟩
  have hd := delay_nonneg p he.1.le
  constructor
  · intro n hn
    obtain ⟨hr,hc,hl⟩ := m.rank _ he _ hn i
    have hv := rankRate_nonneg p s n
    refine ⟨⟨(mul_le_mul_of_nonneg_right h₁ hv).trans hr,hc⟩,
      (mul_le_mul_of_nonneg_right h₄ (add_nonneg hd hv)).trans
        (two_scale_lower m.pos m.large h.price hl (h.transfer he hs m hn i)),?_⟩
    cases i with
    | whole => exact m.finite _ he _ hn
    | fromEntry => exact (m.reached _ he n).trans ((m.arcs _ he).2 _ hn)
    | arcs => exact (m.arcs _ he).2 _ hn
  · split
    · next h' => obtain ⟨rfl,rfl⟩ := h'; exact h₃.trans (h.strong_gap he)
    · next h' =>
      refine ⟨(mul_le_mul_of_nonneg_right h₂ hd).trans (h.separation he hs i),?_⟩
      cases i with
      | whole => exact m.weak _ he (hs.2.lt_of_ne fun hh => h' ⟨hh,rfl⟩)
      | fromEntry => exact (m.reached _ he pde).trans (m.arcs _ he).1
      | arcs => exact (m.arcs _ he).1

theorem PairedPaths.partB (h : PairedPaths j₀ B₀ R₀ S) (hB : 0 < B₀)
    (hc : 0 < c₁) (hd : 0 < c₂)
    (hf : ∀ e ∈ Ioc 0 S.ε₀, IntrinsicWitness (chosen p B₀ R₀) S c₁ e)
    (hg : ∀ e ∈ Ioc 0 S.ε₀, TopWitness (chosen p B₀ R₀) S c₂ e) :
    PartB (chosen p B₀ R₀) S := by
  let p' := chosen p B₀ R₀
  have hs : SeparatedFamily p' q.K S c₁ c₂ :=
    ⟨h.passage,q.domain.entry,h.radius.1,hc,hd,hf,hg⟩
  have hz := h.sectionA.1.1.healthy hs.bpos hs.radius
  have hh : 1/2 < p'.h := q.domain.order
  refine ⟨fun n => ⟨hz _,fun e he => h.bounded he n⟩,fun s ht => ?_⟩
  obtain ⟨c,C,hu⟩ := h.upper hB ht
  have hr := hs.rates ht hu
  exact ⟨hr,hr.set_limits hh h.small hz (fun i _ n e he => hs.points_healthy he i n)
    (h.pair.inner hh hB ht.2 h.passage),hr.vanishing hh ht.2⟩

end FoldManifolds
