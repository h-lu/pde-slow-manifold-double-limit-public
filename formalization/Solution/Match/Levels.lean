module
public import Solution.Match.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-age smoothing at all common levels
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

theorem Flight.hit_smooth (h : Flight z a r D₀ ι e n Y t u) (hD : D₀ < -ub p)
    (hv : v ∈ Icc 0 t) (hx : 0 ≤ aMean (Y v)) :
    RowSmooth p (ageCost p q.l q.b q.C a) (Y v).fst ∧
    RowSmooth p (ageCost p q.l q.b q.C a) (Y v).snd := by
  have hi := Icc_subset_Icc_right h.exit.2.le hv
  have hh : a ≤ e*v := by linarith only [(div_le_iff₀ h.rate).mp (h.hit_late hD hv hx),h.age]
  exact ⟨h.fast _ hi hh,h.smooth q.domain h.age hi hh⟩

theorem PathBounds.level_tolerance (j₀ : PathBounds z) (hδ : 0 < δ) :
    ∃ Δ > 0, ∀ {e : ℝ} {n m : ℕ} {Y Z : Path} {t u t' u' v v' : ℝ},
      FlightPair z j₀.a j₀.r j₀.D₀ j₀.width e n m Y Z t u t' u' (p.h-1) Δ →
      e ≤ j₀.D₀ → v ∈ Icc 0 t → v' ∈ Icc 0 t' → 0 ≤ aMean (Y v) →
        aMean (Y v) = aMean (Z v') → ‖Y v-Z v'‖ < δ := by
  obtain ⟨R,hR,hr⟩ := j₀.stage.local_bound
  obtain ⟨η,hη,hi⟩ := RowSmooth.uniform q.domain.length (ageCost p q.l q.b q.C j₀.a) (half_pos hδ)
  obtain ⟨Δ,hΔ,hu⟩ := ((show ∀ᶠ Δ in 𝓝[>] (0:ℝ), Δ ∈ Ioc 0 R from Ioc_mem_nhdsGT hR).and
    (tiny_mul (alignGain z j₀.c j₀.H j₀.P₀ j₀.N) hη)).exists
  refine ⟨Δ,hΔ.1,?_⟩
  intro e n m Y Z t u t' u' v v' h he hv hv' hx hh
  have hd := (h.level j₀.stage he (hr Δ hΔ) j₀.negative hv hv' hx hh).1.trans hu.le
  obtain ⟨hf,hg⟩ := h.first.hit_smooth j₀.negative hv hx
  obtain ⟨hf',hg'⟩ := h.second.hit_smooth j₀.negative hv' (hx.trans_eq hh)
  obtain ⟨hu,hv⟩ := observed_components p (p.h-1) (Y v) (Z v')
  exact (pair_norm_le _).trans_lt ((add_lt_add (hi _ _ hf hf' (hu.trans hd))
    (hi _ _ hg hg' (hv.trans hd))).trans_eq (add_halves δ))

theorem path_rank_tolerance (p : Data) (hΔ : 0 < Δ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ (n:ℝ)^(p.h-1-p.h-2) ≤ Δ := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rankRate (show p.h-1-2 < p.h by linarith)).eventually (eventually_le_nhds hΔ)]
    with n hn hh
  exact ⟨hn,by rw [show p.h-1-p.h-2 = p.h-1-2-p.h by ring]; exact hh⟩

theorem projected_tolerance (hL : 0 < p.L) (hs : s ∈ Icc (-p.h) p.h) (hs' : s < p.h)
    (R : ℝ) (hΔ : 0 < Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : W, ‖w‖ ≤ R → ‖lower p s (atBase p (clip n w)-atBase p w)‖ ≤ Δ := by
  filter_upwards [eventually_gt_atTop 0,
    ((tendsto_rankRate hs').const_mul (lengthFactor p*R)).eventually
      (eventually_le_nhds (by simpa using hΔ))] with n hn ht w hw
  rw [lower_sub p hs.2,norm_sub_rev,← lower_sub p hs.2,atBase_sub,
    show ext (w-clip n w) = ext w-ext (clip n w) from extLI.map_sub _ _,ext_clip]
  refine (lower_tail_estimate _ hs.2 _ _).trans ((mul_le_mul_of_nonneg_right
    (weight_to_power hL hs hn) (norm_nonneg _)).trans ?_)
  rw [norm_ext,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (lengthFactor_pos _).le)
    (by positivity)).trans ht

end FoldManifolds

