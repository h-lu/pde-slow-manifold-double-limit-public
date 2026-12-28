module
public import Solution.Threshold.Criterion
public import Solution.Threshold.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual flat class members and the portion above the age threshold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {K : Set Reaction} {l : ℕ} {h b ρ B C d : ℝ}
  {P₀ : Reaction → Data} {C₀ : Reaction → ℝ} {S : Reaction → Family}

theorem flat_member_ages (hK : Rich l K) (hp : Shared h b ρ B K P₀) (hh : 1/2 < h)
    (hb : 0 < b) (hB : 0 < B)
    (ht : ∀ F ∈ K, Realizes (P₀ F) C (C₀ F) (S F)) :
    ∃ a ∈ Ioc 0 (Real.exp (-1)), let F := flatReaction B a
      F ∈ K ∧ FlatPair F ∧ ∃ D₀ > 0, ∀ R ∈ Ioc 0 ((P₀ F).r/4),
        b < theta (S F) R ∧ theta (S F) R ≤ b + D₀*R^2 := by
  obtain ⟨a,ha,hF,hf⟩ := hK.fixed_flat_pair hB
  let F := flatReaction B a
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := hp F hF
  have hc : SectionCore (P₀ F) C (S F) := (ht F hF).2.1.1.1.1
  have h' := hc.flat_ages (hh.trans_eq h₁.symm) h₂ (by rw [h₀]; exact hf) (hb.trans_eq h₃.symm)
  rw [h₃] at h'
  exact ⟨a,ha,hF,hf,h'⟩

/-- For a limiting ratio strictly above the critical value the antecedent in
the boundary implication fails on a common interval of positive radii. -/
theorem supercritical_member (hK : Rich l K) (hp : Shared h b ρ B K P₀) (hh : 1/2 < h)
    (hb : 0 < b) (hB : 0 < B) (hr : ∀ F ∈ K, 0 < (P₀ F).r)
    (ht : ∀ F ∈ K, Realizes (P₀ F) C (C₀ F) (S F)) (hd : b < (2*h+2)*d) :
    ∃ F ∈ K, FlatPair F ∧ ∃ r ∈ Ioc 0 ((P₀ F).r/4), ∀ r' ∈ Ioc 0 r,
      b < theta (S F) r' ∧ theta (S F) r' < (2*h+2)*d := by
  obtain ⟨a,_,hF,hf,M₀,hM,hage⟩ := flat_member_ages hK hp hh hb hB ht
  let F := flatReaction B a
  have h₀ : ∀ᶠ r : ℝ in 𝓝[>] 0, b + M₀*r^2 < (2*h+2)*d :=
    ((show ContinuousAt (fun r => b + M₀*r^2) (0:ℝ) by fun_prop).eventually_lt
      continuousAt_const (by simpa using hd)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr',ht'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc 0 ((P₀ F).r/4)
    from Ioc_mem_nhdsGT (div_pos (hr F hF) (by norm_num))).and h₀).exists
  refine ⟨F,hF,hf,r,hr',fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hage t ⟨ht.1,ht.2.trans hr'.2⟩
  exact ⟨h₁,h₂.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.1.le ht.2 2) hM.le) _).trans_lt ht')⟩

theorem boundary_above (hK : Rich l K) (hp : Shared h b ρ B K P₀) (hh : 1/2 < h)
    (hb : 0 < b) (hB : 0 < B) (hr : ∀ F ∈ K, 0 < (P₀ F).r)
    (ht : ∀ F ∈ K, Realizes (P₀ F) C (C₀ F) (S F)) (hd : b < (2*h+2)*d)
    (e : ℕ → ℝ) (N : ℕ → ℕ) :
    let a := P₀ (quadratic 2)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F ∈ K, FlatPair F ∧ ∃ r ∈ Ioc 0 ((P₀ F).r/4),
      ∀ r' ∈ Ioc 0 r, a.b < theta (S F) r' ∧
      ((2*a.h+2)*d < theta (S F) r' →
        Tendsto (fun j => Z (S F) .gap (e (φ j)) (N (φ j)) a.ρ r') atTop (𝓝 1) ∧
        Above (fun j => Z (S F) .relative (e (φ j)) (N (φ j)) a.ρ r') 0) := by
  obtain ⟨F,hF,hf,r,hR,hθ⟩ := supercritical_member hK hp hh hb hB hr ht hd
  obtain ⟨_,h₁,_,h₂,_⟩ := hp _ hK.models.2
  refine ⟨id,strictMono_id,F,hF,hf,r,hR,fun t ht => ?_⟩
  rw [h₁,h₂]
  exact ⟨(hθ _ ht).1,fun hn => False.elim (not_lt.mpr (hθ _ ht).2.le hn)⟩

end FoldManifolds

