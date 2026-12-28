module
public import Solution.Rank.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convergence of the value and operator norm for a fixed prefix
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t K b C M H N δ R : ℝ} {l n j : ℕ}
  {r : ι → ℕ} {κ : ℕ → Critical} {v w : ι → W} {z a : W} {k : Critical} {A : ℝ → ℝ}
  {S : Family}
variable {f : Frame} {F : ℕ → D → Path} {x y : D} {u X₀ : ι → D} {T : ℕ → ℕ → D → Path}
variable {D₀ : ℝ}

namespace RankJets
variable (q : RankJets p l K b C M e H N δ R S T)
include q

theorem strip_wide :
    strip (horizon p e) (2*p.r) ⊆ wideSet p e := fun _ hx =>
  (jetDomain_mem q.force.order q.force.entry q.chain.parameter.1 hx).1

theorem uniform_value (hr : D₀ < 2*p.r) (hj : J p e ≤ j) :
    TendstoUniformlyOn (prefixMap p e S j) (prefixMap p e S j pde) atTop
      (strip (horizon p e) D₀) := by
  obtain ⟨U,hc,hs,hm⟩ := active_compact ((J_pos p e).trans_le hj) hr (horizon p e)
  have ht := q.compact_values hc (hs.trans q.strip_wide) hj
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with n hn x hx
  have hy := hn _ (hm hx)
  have ha := q.strip_wide (show x ∈ strip (horizon p e) (2*p.r) from ⟨hx.1,hx.2.trans hr⟩)
  rwa [prefixMap,prefixMap,(q.jets pde).value_active ha hj,(q.jets n).value_active ha hj] at hy

theorem uniform_column (hr : D₀ < 2*p.r) (hj : J p e ≤ j) :
    TendstoUniformlyOn (fun n => fderiv ℝ (prefixMap p e S j n))
      (fderiv ℝ (prefixMap p e S j pde)) atTop (strip (horizon p e) D₀) := by
  have hj' := (J_pos p e).trans_le hj
  obtain ⟨U,hc,hs,hm⟩ := active_compact hj' hr (horizon p e)
  obtain ⟨V,hv,hu⟩ := active_units_compact hj'
  have ht := q.compact_derivative hc (hs.trans q.strip_wide) hv hj
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht (ε/2) (half_pos hε)] with n hn x hx
  have ha := q.strip_wide (show x ∈ strip (horizon p e) (2*p.r) from ⟨hx.1,hx.2.trans hr⟩)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
    (fun u h => ?_)) (half_lt_self hε)
  have hi := hn (activeCL j x, activeCL j u) ⟨hm hx,hu u h⟩
  rw [dist_eq_norm] at hi
  rw [sub_apply,prefixMap,prefixMap,(q.jets pde).column_active ha hj,
    (q.jets n).column_active ha hj]
  exact hi.le

end RankJets

theorem activeHigh_fix (p : Data) (e : ℝ) (hj : J p e ≤ j) (hn : j ≤ n) (x : D) :
    P j (activeHigh p n e x) = P j (activeHigh p pde e x) := by
  have hj' := (J_pos p e).trans_le hj
  change P j (ext (clip n x.snd-activeLow p n e x.snd)) =
    P j (ext (clip pde x.snd-activeLow p pde e x.snd))
  rw [← ext_clip,← ext_clip,clip_sub,clip_sub,clip_nest hj' hn,clip_pde,
    large_active p e (hj.trans hn)]

def lifted (S : Family) (e : ℝ) (n : ℕ) := lift n (S.m e n).ψ

def rankTail (p : Data) (e : ℝ) (S : Family) (j n : ℕ) := remainder p n e (S.m e n) j

theorem lift_prefix_difference (p : Data) (S : Family) (e : ℝ) (hj : J p e ≤ j) (hn : j ≤ n) :
    lifted S e pde - lifted S e n =
      (prefixMap p e S j pde - prefixMap p e S j n) +
        (rankTail p e S j pde - rankTail p e S j n) := by
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,lifted,lift_decomposition p _ e,rankTail,
    remainder_formula,centeredPrefix_apply,activeHigh_fix p e hj hn,large_active p e (hj.trans hn),
    prefixMap,evalPrefix]
  abel

end FoldManifolds

