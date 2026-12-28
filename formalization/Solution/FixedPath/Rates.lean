module
public import Solution.FixedPath.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank upper bounds and uniform pairing with the singular family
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

namespace FixedPaths
variable (h : FixedPaths j₀ B₀ R₀ S)
include h

theorem low_distance (he : e ∈ Ioc 0 S.ε₀) (hs : s ∈ Icc (-p.h) p.h) (n : ℕ) :
    hd p s (manifold (chosen p B₀ R₀) n (S.m e n)) (reached (chosen p B₀ R₀) n (S.m e n)) ≤
      lowAllowance z R₀ * rankRate p s (J (chosen p B₀ R₀) e) :=
  (h.stopped he n).low_distance (endFactor_pos _).le h.radius.1 q.domain.length
    ((h.inputs e he).labels n) hs

theorem arc_rank :
    ∃ C > 0, ∀ e ∈ Ioc 0 S.ε₀, ∀ s ∈ Icc (-p.h) p.h, ∀ n, 0 < n →
      matched (chosen p B₀ R₀) s n (gamma (S.m e n)) (gamma (S.m e pde)) ≤
        C * rankRate p s n := by
  obtain ⟨D,hD,h₁⟩ := j₀.stage.ordered_bound
  have hr := zero_lt_one.trans_le h.price
  refine ⟨D*modelInput q B₀ R₀,mul_pos hD hr,fun e he s hs n hn => ?_⟩
  rw [mul_assoc]
  have hh := mul_pos hr (rankRate_pos p s hn)
  refine matched_le (mul_pos hD hh).le (fun w hw => ?_)
  obtain ⟨u,u',hu⟩ := h.inlet_pair he hn hw hs
  exact h₁ hu (h.paths e he n).small hh

theorem rank_upper : RankUpper (chosen p B₀ R₀) S := by
  let p' := chosen p B₀ R₀
  obtain ⟨D,hD,hh⟩ := h.arc_rank
  have hr := zero_lt_one.trans_le h.price
  have ht := endFactor_pos z
  have hl := lowAllowance_pos z h.radius.1
  refine ⟨D + lowAllowance z R₀ + (endFactor z+1)*modelInput q B₀ R₀,by positivity,?_⟩
  intro e he s hs n hn
  have h₀ := hh e he s hs n hn
  have hm := h.bounded he n
  have hm' := h.bounded he pde
  have hx : hd p' s (reached p' n (S.m e n)) (reached p' pde (S.m e pde)) ≤
      D * rankRate p s n := (hd_le_matched hs.2 hm.2 hm'.2).trans h₀
  have hp := rankRate_pos p s hn
  have hD' : D ≤ D + lowAllowance z R₀ + (endFactor z+1)*modelInput q B₀ R₀ :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right hl.le) (by positivity)
  intro i
  cases i with
  | arcs => exact h₀.trans (mul_le_mul_of_nonneg_right hD' hp.le)
  | fromEntry => exact hx.trans (mul_le_mul_of_nonneg_right hD' hp.le)
  | whole =>
    change hd p' s (manifold p' n (S.m e n)) (manifold p' pde (S.m e pde)) ≤ _
    rcases le_total (J p' e) n with hj|hj
    · have hw := (h.stopped he n).whole_distance (h.stopped he pde) ht.le
        (mul_pos hr hp).le hs.2 (fun w hw v hv => (h.inputs e he).large n hj w hw s hs v hv)
      rw [← mul_assoc] at hw
      exact hw.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_pos hD hl).le) hp.le)
    · obtain ⟨_,hf⟩ := h.passage.local_passage he n
      rw [hf.low_manifold hn hj]
      refine (hd_triangle hs.2 hm.2 hm'.2 _).trans ?_
      rw [hd_comm p' s (reached p' pde _),add_mul,add_mul]
      refine le_add_of_le_of_nonneg (add_le_add hx ?_) (by change 0 ≤ _ * rankRate p s n; positivity)
      exact (h.low_distance he hs pde).trans
        (mul_le_mul_of_nonneg_left (rankRate_mono hs.2 hn hj) hl.le)

end FixedPaths


structure FixedPaired (j₀ : PathBounds z) (B₀ R₀ : ℝ) (S : Family) : Prop extends
    FixedPaths j₀ B₀ R₀ S where
  pair : Paired (chosen p B₀ R₀) S

theorem FixedPaired.narrow (h : FixedPaired j₀ B₀ R₀ S) (hE : E₀ ∈ Ioc 0 S.ε₀) :
    FixedPaired j₀ B₀ R₀ (S.narrow E₀) :=
  ⟨h.toFixedPaths.narrow hE,h.pair.narrow hE.2⟩

theorem FixedPaths.paired (h : FixedPaths j₀ B₀ R₀ S)
    {j₁ : ComparisonPlan j₀} (ht : j₁.tube R₀) :
    ∀ᶠ E₀ in 𝓝[>] (0:ℝ), FixedPaired j₀ B₀ R₀ (S.narrow E₀) := by
  obtain ⟨c,_,C,hC,hm⟩ := h.passage.local_graph
  filter_upwards [Ioc_mem_nhdsGT h.small,eventually_smaller (j₁.small_times C)] with E₀ hE hh
  refine ⟨h.narrow hE,z.arcPrice (j₁.price C) j₁.c,z.arcPrice_pos _ (j₁.price_pos hC),?_⟩
  intro e he n w hw
  obtain ⟨he',hs⟩ := hh _ he
  have hi := Ioc_subset_Ioc_right hE.2 he
  obtain ⟨hp,hg⟩ := hm _ hi n
  rw [h.series] at hg
  have hb := j₁.pair ht hw hC (h.paths _ hi n) hp hg he' hs
  rw [← h.series] at hb
  exact hb


end FoldManifolds

