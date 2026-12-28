module
public import Solution.Cone.Flight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common neighborhood of the entrance for all ranks
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {q : PreparedModel p} {γ β₀ : ℝ}
variable {z : Corridor q}

def AllFlights (z : Corridor q) (a r D₀ ι β e : ℝ) :=
  ∀ n : ℕ, ∀ Y : Path, Extended p n e 0 (horizon p e) (Y - meanPath p e) →
    ‖Y 0-rootState p‖ ≤ β → ∃ t u, Flight z a r D₀ ι e n Y t u

theorem Launch.uniform (h : Launch z a D₀ ι s γ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ β > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), AllFlights z a r D₀ ι β e := by
  have hc := z.vertical.cone q.domain h.age h.width z.positive z.lower
  have hb := lt_min z.near h.band.margin
  filter_upwards [Ioc_mem_nhdsGT (lt_min z.crossing.positive one_pos),
    Ioc_mem_nhdsGT (show 0 < D₀/4 by have := h.distance; positivity),
    tiny_mul (phaseLip p q.l q.b q.C) hb,h.startup,hc] with r hr hr' hδ hu hcone
  have hq := z.crossing.shrink hr.1 (le_min_iff.mp hr.2).1
  obtain ⟨R,hR⟩ := hq.radius
  obtain ⟨β,hβ,hβ'⟩ := exists_between (lt_min hR.pos (lt_min z.near h.band.pos))
  refine ⟨β,hβ,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr.1,Ioc_mem_nhdsGT z.near,
    tiny_mul (2*z.d) (mul_pos hq.signs.pos hq.signs.small.1),hu] with e he he' ht hstart
  intro n Y hy hx
  obtain ⟨ha,hw⟩ := hq.near hR (hx.trans (lt_min_iff.mp hβ').1.le)
  obtain ⟨t,u,hY⟩ := hq.crossing he hy ⟨ha.1,ha.2.trans (neg_neg_of_pos hR.pos)⟩
    (hw.trans (half_lt_self hr.1))
  have hh := (aMean_difference _ _).trans_lt (hx.trans_lt (lt_min_iff.mp hβ').2)
  rw [aMean_root] at hh
  exact ⟨t,u,h.fly he hr.2 he'.2 hr'.2 ht hY hδ.le hh hstart hcone⟩

theorem Corridor.uniform (z : Corridor q) :
    ∀ᶠ ι in 𝓝[>] (0:ℝ), ∀ᶠ D₀ in 𝓝[>] (0:ℝ),
      ∃ a > 0, 8*a < p.b/4 ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
        ∃ β > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), AllFlights z a r D₀ ι β e := by
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ι hι
  filter_upwards [z.launch hι] with D₀ hD
  obtain ⟨a,s,γ,h⟩ := hD
  exact ⟨a,h.age,h.band.time.2,h.uniform⟩

end FoldManifolds

