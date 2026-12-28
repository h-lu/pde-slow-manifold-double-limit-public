module
public import Solution.Raw.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical first hits for the raw entrance at every rank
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

theorem Flight.stop_path (h : Flight z a r D₀ ι e n Y t u) : Stop p n e 0 t Y :=
  (h.physical.prefix (Ioo_subset_Icc_self h.exit)).stop q.domain.order q.domain.length
    h.rate.le h.first

theorem Flight.before (h : Flight z a r D₀ ι e n Y t u) : t < horizon p e :=
  (h.exit.2.trans_le h.test).trans (testEnd_mem q.domain.entry h.rate).2

theorem Flight.late_strict (h : Flight z a r D₀ ι e n Y t u) (hD : D₀ < -ub p)
    (hv : v ∈ Icc 0 t) (hx : 0 ≤ aMean (Y v)) : v ∈ Ioo (3*a/e) u :=
  ⟨(div_lt_div_of_pos_right (by linarith [h.age]) h.rate).trans_le
    (h.hit_late hD hv hx),hv.2.trans_lt h.exit.2⟩

theorem Flight.fixed_exit (h : Flight z a r D₀ ι e n (fun v => m₂.flow (par v w₀)) t u)
    (hD : D₀ < -ub p) :
    FixedExit p e (min (z.c*e) z.γ) m₂.flow w₀ t := by
  let hi := Ioo_subset_Icc_self h.exit
  have hh : aMean (m₂.flow (par t w₀)) = p.ρ := h.first.2.1
  have hp := q.block.tests.sections.2.1
  have hx := h.late_strict hD (right_mem_Icc.mpr h.exit.1.le) (hp.le.trans_eq hh.symm)
  refine ⟨⟨h.exit.1,h.before⟩,h.initial_negative hD (left_mem_Icc.mpr
    (div_nonneg (by linarith [h.age]) h.rate.le)),h.first,?_,
    (min_le_right _ _).trans (h.speed _ hi ((half_le_self hp.le).trans_eq hh.symm)),
    fun _ hs => h.inside _ (Icc_subset_Icc_right hi.2 hs)⟩
  exact (min_le_left _ _).trans ((h.rise.lower _ (Ioo_subset_Icc_self hx)).trans_eq
    (h.rise.derive t hx).deriv.symm)

theorem raw_invariant (hh : 1/2 < p.h) (hL : 0 < p.L) (he : 0 ≤ e)
    (h : ∀ w ∈ ballN n p.r, Stop p n e 0 (m₂.exit w) (rawPath m₂ w)) :
    Invariant p n e (tube p n m₂) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨m₂.exit x.snd-x.fst,fun t => rawPath m₂ x.snd (t+x.fst),?_,
    (h _ hx.1).restart hh hL he hx.2,fun t ht => ?_⟩
  · dsimp only; rw [zero_add]; rfl
  exact ⟨par (t+x.fst) x.snd,⟨hx.1,hx.2.1.trans (le_add_of_nonneg_left ht.1),
    le_sub_iff_add_le.mp ht.2⟩,rfl⟩

namespace RawStage
variable (h : RawStage j₀ R₀ δ M e)
include h

theorem big (hw : w₀ ∈ ballN n R₀) : w₀ ∈ ballN n (2*R₀) :=
  ⟨hw.1,by linarith [hw.2,h.radius.1]⟩

theorem stops (hw : w₀ ∈ ballN n R₀) :
    Stop p n e 0 ((freeRaw q e n).exit w₀) (rawPath (freeRaw q e n) w₀) :=
  (h.arcs (h.big hw)).elim fun _ hu => hu.stop_path

theorem fixed (hw : w₀ ∈ ballN n R₀) :
    FixedExit p e (min (z.c*e) z.γ) (freeRaw q e n).flow w₀ ((freeRaw q e n).exit w₀) :=
  (h.arcs (h.big hw)).elim fun _ hu => Flight.fixed_exit (m₂ := freeRaw q e n) hu j₀.negative

theorem hit (hw : w₀ ∈ ballN n R₀) (ha : α ∈ Icc 0 p.ρ) :
    (freeRaw q e n).hit w₀ α ∈ Ioc 0 ((freeRaw q e n).exit w₀) ∧
      First (aMean ∘ rawPath (freeRaw q e n) w₀) 0 ((freeRaw q e n).hit w₀ α) α :=
  (h.stops hw).hit ha (h.fixed hw).negative

theorem clock_value (hw : w₀ ∈ ballN n R₀) (ht : t ∈ Icc 0 ((freeRaw q e n).exit w₀)) :
    bMean (rawPath (freeRaw q e n) w₀ t) = clock p e t :=
  (h.extend (h.big hw).2 n).full_clock (Icc_subset_Icc_right (h.fixed hw).time.2.le ht)

theorem invariant (n : ℕ) : Invariant p n e (tube {p with r := R₀} n (freeRaw q e n)) :=
  raw_invariant (p := {p with r := R₀}) q.domain.order q.domain.length h.rate.le
    (fun _ hw => h.stops hw)

end RawStage

end FoldManifolds
