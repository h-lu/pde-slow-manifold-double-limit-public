module
public import Solution.FixedRank.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite active coordinates and compact convergence of each prefix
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

namespace BandRank
variable (q : BandRank p l K b C M e H N δ R S T)
  (hr : Tendsto r φ atTop) (hx : x ∈ wideSet p e) (hz : Tendsto X₀ φ (𝓝 x))
include q hr hx hz

theorem evaluation (hj : J p e ≤ j) :
    Tendsto (fun i => prefixMap p e S j (r i) (X₀ i)) φ (𝓝 (prefixMap p e S j pde x)) :=
  (q.values hr hx hz hj).eval (wide_step hx) ((timeCL.continuous.tendsto _).comp hz)
    ((hz.eventually ((wide_open _ _).eventually_mem hx)).mono fun _ hi => wide_step hi)

theorem derivative (hu : Tendsto u φ (𝓝 y)) (hj : J p e ≤ j) :
    Tendsto (fun i => prefixJet p e S j (r i) (X₀ i,u i)) φ (𝓝 (prefixJet p e S j pde (x,y))) := by
  have hd := (q.columns hr hx hz hu hj).eval (wide_step hx)
    (s := fun i => (X₀ i).fst) ((timeCL.continuous.tendsto _).comp hz)
    ((hz.eventually ((wide_open _ _).eventually_mem hx)).mono fun _ hi => wide_step hi)
  rw [show prefixJet p e S j pde (x,y) = _ from (q.jets pde).derivative hx j y]
  refine hd.congr' ?_
  filter_upwards [hz.eventually ((wide_open _ _).eventually_mem hx)] with i hi
  exact ((q.jets (r i)).derivative hi j (u i)).symm

omit hr hx hz in
theorem compact_values {U : Set D} (hc : IsCompact U) (hm : U ⊆ wideSet p e)
    (hj : J p e ≤ j) :
    TendstoUniformlyOn (prefixMap p e S j) (prefixMap p e S j pde) atTop U := by
  refine continuous_convergence_uniform hc
    (fun _ hy => ((q.jets pde).smooth (hm hy) j).continuousAt.continuousWithinAt) ?_
  intro z hz
  exact q.evaluation tendsto_fst (hm hz) (tendsto_snd.mono_right nhdsWithin_le_nhds) hj

omit hr hx hz in
theorem compact_derivative {U V : Set D} (hc : IsCompact U) (hm : U ⊆ wideSet p e)
    (hv : IsCompact V) (hj : J p e ≤ j) :
    TendstoUniformlyOn (prefixJet p e S j) (prefixJet p e S j pde) atTop (U ×ˢ V) := by
  refine continuous_convergence_uniform (hc.prod hv) ?_ ?_
  · intro z hz
    exact ((((q.jets pde).smooth (hm hz.1) j).continuousAt_fderiv one_ne_zero).comp
      continuousAt_fst).clm_apply continuousAt_snd |>.continuousWithinAt
  · intro z hz
    have hz' : Tendsto Prod.snd (atTop (α := ℕ) ×ˢ 𝓝[U ×ˢ V] z) (𝓝 z) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    exact q.derivative tendsto_fst (hm hz.1) (continuous_fst.continuousAt.tendsto.comp hz') (continuous_snd.continuousAt.tendsto.comp hz') hj

end BandRank

namespace BandRank
variable (q : BandRank p l K b C M e H N δ R S T)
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

end BandRank


end FoldManifolds
