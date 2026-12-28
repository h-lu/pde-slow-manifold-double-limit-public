module
public import Solution.FixedChart.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage in a prescribed patch before the first exit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : FoldManifolds.E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H H₀ T : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ c₀ : ℝ}
variable {κ : ℕ → Critical} {raw : ℝ → ℕ → Raw} {E C₀ : ℝ}


variable {γ ι : ℝ} {g₀ : ℝ → ℕ → W → W}

def OnStrip (p : Data) (ι : ℝ) (S : Family) :=
  ∃ a ∈ Ioo 0 (p.b/4), ∀ e ∈ Ioc 0 S.ε₀, ∀ n, ∀ w ∈ ballN n p.r, ∀ θ ∈ Icc 0 a,
    let v := (S.crit n).red w θ
    let m := S.m e n
    θ/e < m.τ w ∧ InPatch p ι (pt (U (S.crit n) v) v) ∧ InPatch p ι (m.ψ (par (θ/e) w))

theorem FixedStopped.on_strip (h : FixedStopped p l K b C M H₀ a T c δ S g₀)
    (hρ : 0 < p.ρ) (hτ : τ ∈ Ioo 0 (p.b/4))
    (hu : γ < -ub p) (hl : K*γ ≤ ι)
    (hred : ∀ n, ∀ w ∈ ballN n p.r, ∀ θ ∈ Icc 0 τ, let v := (S.crit n).red w θ
      InPatch p ι (pt (U (S.crit n) v) v))
    (hψ : ∀ e ∈ Ioc 0 S.ε₀, ∀ n, ∀ w ∈ ballN n p.r, ∀ t ≥ 0, e*t ≤ τ →
       ‖(S.m e n).ψ (par t w)-rootState p‖ < γ) :
    OnStrip p ι (stoppedFamily p S g₀) := by
  obtain ⟨_,_,_,_,hh⟩ := h.passage.local_graph
  refine ⟨τ,hτ,fun e he n w hw θ hθ => ?_⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 (θ/e)) :=
    hψ _ he n w hw _ hs.1 (by rw [mul_comm]; exact ((le_div_iff₀ he.1).mp hs.2).trans hθ.2)
  have he' := hd _ (right_mem_Icc.mpr (div_nonneg hθ.1 he.1.le))
  refine ⟨(hh e he n).1.before hρ hw ?_,hred n w hw θ hθ,
    inPatch_close h.force.order h.force.length h.force.alg
      ((mul_lt_mul_of_pos_left he' (zero_lt_one.trans_le h.force.alg.1)).trans_le hl)⟩
  intro s hs
  have hi := (aMean_difference _ _).trans_lt (hd s hs)
  rw [aMean_root] at hi
  change aMean ((S.m e n).ψ (par s w)) < 0
  linarith [(abs_lt.mp hi).2]

theorem PreparedModel.on_strip (q : PreparedModel p) (a : ℝ) (hι : 0 < ι) :
  ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ E > 0, ∀ H₀ T c δ S g,
    FixedStopped {p with r := z} q.l q.K q.b q.C q.M H₀ a T c δ S g →
    S.crit = q.κ → S.ε₀ ≤ E →
    OnStrip {p with r := z} ι (stoppedFamily {p with r := z} S g) := by
  have hk := q.block.kpos
  have hu := q.block.tests.sections.negative
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (lt_min (neg_pos.mpr hu) (div_pos hι hk))
  obtain ⟨u,hu',hred⟩ := q.series.reduced_strip hι
  obtain ⟨v,hv,hψ⟩ := q.domain.band_near q.block.tests.sections q.reaction hγ a
  unfold BandNear at hψ
  filter_upwards [hψ,Ioc_mem_nhdsGT hu'.1] with z hz hz'
  obtain ⟨E,hE,he⟩ := short_parameter hz
  refine ⟨E,hE.1,fun H₀ T c δ S g hS hcrit hsmall =>
    hS.on_strip q.block.tests.sections.2.1 (τ := min u v)
    ⟨lt_min hu'.1 hv.1,(min_le_left _ _).trans_lt hu'.2⟩
    (lt_min_iff.mp hγ').1 (by
      rw [mul_comm]; exact (le_div_iff₀ hk).mp (lt_min_iff.mp hγ').2.le) ?_ ?_⟩
  · intro n w hw θ hθ
    rw [hcrit]
    exact hred n w ⟨hw.1,hw.2.trans_le hz'.2⟩ θ ⟨hθ.1,hθ.2.trans (min_le_left _ _)⟩
  · intro e h₁ n w hw t ht ht'
    exact he e ⟨h₁.1,h₁.2.trans hsmall⟩ H₀ T c δ S hS.toPricedCharts h₁ n
      (hS.origin _ h₁ n) w hw t ht (ht'.trans (min_le_right _ _))

end FoldManifolds
