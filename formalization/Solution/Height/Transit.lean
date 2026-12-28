module
public import Solution.Height.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The homogeneous exit overshoots the fold by at least a constant times ε^(2/3)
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

theorem strip_cost (hη : 0 < η) (he : η^3 = e) (h : s < u)
    (hD : 0 < D₀) (hh : η/(u-s) ≤ D₀*η^2) (ht : e*(u-s) ≤ 2*c*η^2) :
    1 ≤ 2*c*D₀ := by
  have hi := (div_le_iff₀ (sub_pos.mpr h)).mp hh
  have hj := mul_le_mul_of_nonneg_left hi hη.le
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp
  rw [← he] at ht
  linarith only [hj,mul_le_mul_of_nonneg_left ht hD.le]

theorem PreparedModel.homogeneous_delay (q : PreparedModel p) :
    ∃ c > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ C > 0, ∀ τ ≤ 0, ∀ t φ,
    Homogeneous p e C τ t φ → c*e^((2:ℝ)/3) ≤ -clock p e t := by
  obtain ⟨c,hc,_,hz⟩ := q.scalar_sign
  obtain ⟨D,hD,hf⟩ := q.flat_force
  have hb := q.domain.entry
  have hρ := q.block.tests.sections.2.1
  have hC := q.domain.budget.scalar.1.1
  have hD' : 0 < D+q.C := by positivity
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT one_pos).and (tiny_mul (2*(D+q.C)) one_pos)).exists
  refine ⟨δ,hδ.1,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hb,foldScale_limit.eventually (eventually_le_nhds hρ),
    foldScale_limit.eventually (eventually_le_nhds one_pos),(foldScale_limit.pow 2).eventually
      (eventually_le_nhds (by simpa using hb)),(foldScale_limit.const_mul q.C).eventually
      (eventually_le_nhds (by simpa using mul_pos hc hδ.1))] with e he hr he' hb' hk C hC' τ ht t φ h
  let η := foldScale e
  have hη : 0 < η := foldScale_pos he.1
  have hη' : η ∈ Ioc 0 p.ρ := ⟨hη,hr⟩
  have heq : η^3 = e := foldScale_cube he.1.le
  have hη₀ : e ≤ η^2 := by
    rw [← heq,pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) he'
  obtain ⟨s,hs,hy,u,hu,v,hv,ha,hv'⟩ := h.strip hb he.1 hC' ht hη'
  rw [← foldScale_sq he.1.le]
  by_contra! hne
  have hs' : clock p e s ≤ δ*η^2 := by
    rcases le_total (clock p e s) 0 with hx|hx
    · exact hx.trans (mul_nonneg hδ.1.le (sq_nonneg _))
    have hz' : clock p e s ≤ p.b := sub_le_self _ (mul_nonneg he.1.le hs.1)
    have h₀ := q.domain.scalar_parameter q.domain.budget.scalar.1
      (show |e| ≤ p.b by rw [abs_of_pos he.1]; exact he.2)
      (show |(0:ℝ)| ≤ p.d by simpa using q.domain.scale.le)
      (show |clock p e s| ≤ 2*p.b by rw [abs_of_nonneg hx]; linarith)
    rw [abs_of_pos he.1] at h₀
    have hh : q.C*e ≤ c*δ*η^2 := by
      rw [← heq,pow_succ,mul_right_comm]
      linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg η)]
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hz _ ⟨hx,hz'⟩,hh,hy,(le_abs_self _).trans h₀]
  have ht' : -δ*η^2 ≤ clock p e t := by linarith only [hne]
  have hm : δ*η^2 ≤ η^2 := mul_le_of_le_one_left (sq_nonneg _) hδ.2
  have hg : |clock p e v| ≤ η^2 := by
    unfold clock at ht' hs' ⊢
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [ht',hm,mul_le_mul_of_nonneg_left (hv.2.le.trans hu.2) he.1.le]
    linarith only [hm,hs',mul_le_mul_of_nonneg_left hv.1.le he.1.le]
  have ha' : |φ v| < q.block.A := by
    rw [abs_of_nonneg ha.1]
    exact (ha.2.trans hr).trans_lt ((le_max_right _ _).trans_lt q.block.upper)
  have hh := hv'.symm.trans_le (q.small_force he hη' hη₀ ha hg hb' (hf _ ha') hD)
  have hlt := strip_cost hη heq hu.1 hD' hh (c := δ) (by
    unfold clock at ht' hs'
    linarith only [ht',hs',mul_le_mul_of_nonneg_left hu.2 he.1.le])
  linarith only [hlt,hδ']

end FoldManifolds
