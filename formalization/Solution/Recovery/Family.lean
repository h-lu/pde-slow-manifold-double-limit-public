module
public import Solution.Recovery.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous embedding and differential control for one chart family
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H N R c C₀ : ℝ} {S : Family}
variable {a T δ : ℝ} {κ : ℕ → Critical}

theorem Separated.small (hs : Separated p C₀ e) (hC : 0 ≤ C₀) (he : e ∈ Ioc 0 (1/16)) :
    Real.exp (C₀/e) * logLoss p (J p e) ≤ e^10 ∧ e^10 ≤ 1/2 := by
  have hu := Real.one_le_exp_iff.mpr (div_nonneg hC he.1.le)
  have hv : Real.exp (C₀/e) ≤ Real.exp (C₀/e)^10 :=
    le_self_pow₀ hu (by decide)
  refine ⟨(mul_le_mul_of_nonneg_right hv (logLoss_pos _ (J_pos p e)).le).trans ?_,?_⟩
  · rw [logLoss,← mul_assoc]
    exact hs
  · exact (pow_le_of_le_one he.1.le (he.2.trans (by norm_num)) (by decide : 10 ≠ 0)).trans
      (he.2.trans (by norm_num))

structure EmbeddedCharts (p : Data) (l : ℕ) (K b C M a T c δ : ℝ) (S : Family) : Prop extends
    AnalyticCharts p l K b C M a T c S where
  root : RootDomain p δ
  entrances : ∀ n, EntranceData p n (S.crit n)
  gap : ∀ e ∈ Ioc 0 S.ε₀, SeedGap p e (forceLip p l b C)

namespace EmbeddedCharts
variable (q : EmbeddedCharts p l K b C M a T c δ S)
include q

theorem small_loss (he : e ∈ Ioc 0 S.ε₀) :
    tailJetCost p l b C M (strongStep p l b C) (Real.exp (c/e)) (Real.exp (c/e)) *
      logLoss p (J p e) ≤ e^10 := by
  have hw := (q.strips e he).1
  have hc := (lateTime_budget q.force.toCutDomain he.1 hw.first (le_refl (1:ℝ))).one
  have hv := (le_mul_of_one_le_right (q.plan he 0).price_nn hc).trans hw.jets
  exact (mul_le_mul_of_nonneg_right hv (logLoss_pos _ (J_pos p e)).le).trans
    ((q.start _ he).1.small q.exponent.le ⟨he.1,he.2.trans q.small.2.le⟩).1

theorem recovery (he : e ∈ Ioc 0 S.ε₀) (n : ℕ) :
    RecoveryPlan p l n K b C M e (strongStep p l b C) (Real.exp (c/e))
      (Real.exp (c/e)) δ S :=
  ⟨q.plan he n,q.root,((q.start _ he).2.2 n).1.construction.1,q.entrances _,q.gap _ he,
    (q.small_loss he).trans ((q.start _ he).1.small q.exponent.le
      ⟨he.1,he.2.trans q.small.2.le⟩).2⟩

theorem simultaneous (he : e ∈ Ioc 0 S.ε₀) :
    ∃ D > 0, ∀ n, Controlled D (lift n (S.m e n).ψ) (strip (horizon p e) (2*p.r)) ∧
      Embedded n (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) ∧
      BiLip D (S.m e n).ψ (cylinder n (horizon p e) (2*p.r)) :=
  ⟨_,chartCost_pos _ _ _ _ _ _ _ _ _,fun n =>
    ⟨(q.recovery he n).strip_control,(q.recovery he n).embedding⟩⟩

end EmbeddedCharts

theorem ChartPlan.embeddings (q : ChartPlan p C₀)
    (h : ForceJets p l K b C M) (hs : Sections p) (hc : mixedExponent p l b C ≤ c)
    (hC : 400*c ≤ C₀) (hb : 1 ≤ p.B) (hB : (10*C₀+1)/deltaH p ≤ p.B) :
    ∃ δ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ E ∈ Ioc 0 q.E, ∀ κ : ℕ → Critical,
      (∀ n, EntranceData {p with r := r} n (κ n)) → ∀ raw E', E' ∈ Ioc 0 E →
      EmbeddedCharts {p with r := r} l K b C M q.c q.M c δ (q.family r E' κ raw) := by
  obtain ⟨δ,hδ,hd⟩ := hs.root_domain h.order h.length h.alg
  refine ⟨δ,hδ,?_⟩
  filter_upwards [q.analytic h hs hc hC hb hB,hd] with r hr h₀
  obtain ⟨E,hE,hh⟩ := hr
  let a := {p with r := r}
  obtain ⟨E',hE',ht⟩ := short_parameter ((seed_gap a h.order h.length hb (forceLip a l b C)).and
    (Ioc_mem_nhdsGT hE.1 : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc 0 E))
  have he := (ht E' ⟨hE'.1,le_rfl⟩).2.2
  exact ⟨E',⟨hE'.1,he.trans hE.2⟩,fun κ hk raw d h₁ =>
    ⟨hh κ hk raw d ⟨h₁.1,h₁.2.trans he⟩,h₀,hk,fun e h₂ =>
      (ht _ ⟨h₂.1,h₂.2.trans h₁.2⟩).1⟩⟩

end FoldManifolds

