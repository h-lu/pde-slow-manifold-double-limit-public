module
public import Solution.Raw.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Galerkin error for the unaugmented stopped tubes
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
variable {m₂ : Raw} {v₁ : D}

def rawArc (m : Raw) (w : W) := timedArc (rawPath m w) (m.exit w)

theorem tube_point (hw : w₀ ∈ ballN n p.r) (ht : t ∈ Icc 0 (m₂.exit w₀)) :
    rawPath m₂ w₀ t ∈ tube p n m₂ := ⟨par t w₀,⟨hw,ht⟩,rfl⟩

theorem raw_union (h : ∀ w ∈ ballN n p.r, 0 < m₂.exit w) :
    tube p n m₂ = unionArcs p n (rawArc m₂) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hp := h _ hx.1
    let t : unitInterval := ⟨x.fst/m₂.exit x.snd,div_nonneg hx.2.1 hp.le,(div_le_one hp).mpr hx.2.2⟩
    refine mem_iUnion₂.mpr ⟨_,hx.1,t,?_⟩
    change rawPath m₂ x.snd (x.fst/m₂.exit x.snd*m₂.exit x.snd) = _
    rw [div_mul_cancel₀ _ hp.ne']; rfl
  intro hy
  obtain ⟨w,hw,t,rfl⟩ := mem_iUnion₂.mp hy
  have hp := h w hw
  exact tube_point hw ⟨mul_nonneg t.2.1 hp.le,mul_le_of_le_one_left hp.le t.2.2⟩

def rawCost (p : Data) (R₀ : ℝ) :=
  max 1 (2*inverseScale p + (rootLip p+1) * lengthFactor p * R₀)

theorem rawCost_pos (p : Data) (R₀ : ℝ) : 0 < rawCost p R₀ :=
  zero_lt_one.trans_le (le_max_left _ _)

namespace RawSeries
variable (h : RawSeries j₀ R₀ δ M C S)
include h

theorem union (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    tube {p with r := R₀} n (S.raw e n) = unionArcs {p with r := R₀} n (rawArc (S.raw e n)) :=
  raw_union fun _ hw => ((h.passage he n).2.2.2.1 _ hw).2.1

theorem bounded (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) : healthy (tube {p with r := R₀} n (S.raw e n)) :=
  (h.passage he n).1

theorem start (he : e ∈ Ioc 0 S.ε₀) (hw : w₀ ∈ ballN n R₀) :
    rawPath (S.raw e n) w₀ 0 = translated p (q.κ n) e w₀ := by
  rw [h.raw]
  exact (h.times e he).1.starts ((h.times e he).1.big hw)

theorem rank_pair (he : e ∈ Ioc 0 S.ε₀) (hn : 0 < n) (hw : ‖w₀‖ < R₀)
    (hs : s ∈ Icc (-p.h) p.h) :
    ∃ u u', FlightPair z j₀.a j₀.r j₀.D₀ j₀.width e n pde
      (rawPath (S.raw e n) (clip n w₀)) (rawPath (S.raw e pde) w₀)
      ((S.raw e n).exit (clip n w₀)) u ((S.raw e pde).exit w₀) u'
      s (rawCost p R₀ * rankRate p s n) := by
  have hw₁ := clip_mem_ballN n hw
  have hw₂ : w₀ ∈ ballN pde R₀ := ⟨clip_pde _,hw⟩
  obtain ⟨u,hu⟩ := h.path he hw₁
  obtain ⟨u',hu'⟩ := h.path he hw₂
  have hv := (h.times _ he).1
  refine ⟨u,u',hu,hu',hu.toMovingFields,hu'.toMovingFields,.top n,hs,?_,Or.inr ⟨hn,?_⟩⟩
  · rw [h.start he hw₁,h.start he hw₂]
    refine (h.stable.raw_rank (hv.data n) (hv.data pde) hn (hv.big hw₂).2 hs e).trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (rankRate_nonneg _ _ _))
    have hi : 1 ≤ rootLip p := h.stable.lip
    have hh := lengthFactor_pos p
    exact add_le_add_right (mul_le_mul_of_nonneg_left hw.le (show 0 ≤ (rootLip p+1)*lengthFactor p from mul_nonneg (by linarith) hh.le)) _
  exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (show s-p.h-2 ≤ s-p.h by linarith)).trans
    (le_mul_of_one_le_left (rankRate_nonneg _ _ _) (le_max_left _ _))

theorem rank_upper :
    ∃ D > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ s ∈ Icc (-p.h) p.h, ∀ n, 0 < n →
      hd p s (tube {p with r := R₀} n (S.raw e n)) (tube {p with r := R₀} pde (S.raw e pde)) ≤
        D * rankRate p s n := by
  obtain ⟨D,hD,h₁⟩ := j₀.stage.ordered_bound
  refine ⟨D*rawCost p R₀,mul_pos hD (rawCost_pos _ _),fun e he s hs n hn => ?_⟩
  have ha (m) := h.bounded he m
  simp_rw [h.union he] at ha ⊢
  refine (hd_le_matched (p := {p with r := R₀}) hs.2 (ha n) (ha pde)).trans ?_
  rw [mul_assoc]
  have hh := mul_pos (rawCost_pos p R₀) (rankRate_pos p s hn)
  refine matched_le (mul_pos hD hh).le (fun w hw => ?_)
  obtain ⟨u,u',hu⟩ := h.rank_pair he hn hw hs
  exact h₁ hu (j₀.small _ (h.times _ he).1.step).1 hh

theorem omission (he : e ∈ Ioc 0 S.ε₀) (hn : 0 < n) :
    ∃ w ∈ tube {p with r := R₀} pde (S.raw e pde), w.snd n = R₀/4 := by
  let b := {p with r := R₀}
  have hw := (omitted_mem (p := b) h.radius.1 n).2
  obtain ⟨hi,ht,_⟩ := (h.passage he pde).2.2.2.1 _ hw
  refine ⟨_,tube_point (m₂ := S.raw e pde) hw (left_mem_Icc.mpr ht.le),?_⟩
  rw [hi]
  exact omitted_at b hn

theorem retains (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    ∀ w ∈ tube {p with r := R₀} n (S.raw e n), P n w.snd = w.snd := by
  rintro _ ⟨x,hx,rfl⟩
  exact (((h.passage he n).2.2.2.1 _ hx.1).2.2.1.1.1.retained hx.2).2

end RawSeries

end FoldManifolds
