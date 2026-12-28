module
public import Solution.FixedRank.Ambient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise rank limits including endpoint velocities and remainder derivatives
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
  (h : ∀ n, BandPlan p l n K b C M e H N D₀ S)
include q h

theorem start_limit (hw : ‖z‖ < 2*p.r) (ht : t ∈ stepInterval p e) :
    Tendsto (fun n => starterMap p n e (S.m e n) (par t z)) atTop
      (𝓝 (starterMap p pde e (S.m e pde) (par t z))) ∧
    ∀ u : D, Tendsto (fun n => fderiv ℝ (starterMap p n e (S.m e n)) (par t z) u) atTop
      (𝓝 (fderiv ℝ (starterMap p pde e (S.m e pde)) (par t z) u)) := by
  have hz : par 0 z ∈ wideSet p e := q.strip_wide
    ⟨⟨le_rfl,by have := q.force.entry; have := q.chain.parameter.1; unfold horizon; positivity⟩,hw⟩
  have hv (n : ℕ) : rankPrefix p S e (J p e) n (par 0 z) t =
      starterMap p n e (S.m e n) (par t z) := by
    rw [rankPrefix,(q.jets n).wide.start_eq hz le_rfl]; rfl
  constructor
  · simpa only [hv,id_eq] using (q.values tendsto_id hz tendsto_const_nhds le_rfl).fixed ht
  intro u
  have hd (n : ℕ) : rankColumn p S e T (J p e) n (par 0 z) u t =
      fderiv ℝ (starterMap p n e (S.m e n)) (par t z) u :=
    (q.jets n).first (h n).base.smooth hz ht u
  simpa only [hd,id_eq] using (q.columns tendsto_id hz tendsto_const_nhds
    (y := u) tendsto_const_nhds le_rfl).fixed ht

theorem chart_limit (hx : x ∈ strip (horizon p e) (2*p.r)) :
    Tendsto (fun n => lifted S e n x) atTop (𝓝 (lifted S e pde x)) ∧
    Tendsto (fun n => fderiv ℝ (lifted S e n) x) atTop (𝓝 (fderiv ℝ (lifted S e pde) x)) := by
  obtain ⟨d,h₁,h₂⟩ := exists_between hx.2
  have hz : x ∈ strip (horizon p e) d := ⟨hx.1,h₁⟩
  exact ⟨(q.full_value h h₂).tendsto_at hz,(q.full_derivative h h₂).tendsto_at hz⟩

theorem remainder_limit (hx : x ∈ strip (horizon p e) (2*p.r)) (hj : J p e ≤ j) :
    Tendsto (fun n => rankTail p e S j n x) atTop (𝓝 (rankTail p e S j pde x)) ∧
    Tendsto (fun n => fderiv ℝ (rankTail p e S j n) x) atTop
      (𝓝 (fderiv ℝ (rankTail p e S j pde) x)) := by
  obtain ⟨d,h₁,h₂⟩ := exists_between hx.2
  have hz : x ∈ strip (horizon p e) d := ⟨hx.1,h₁⟩
  obtain ⟨hv,hd⟩ := q.chart_limit h hx
  have hp := (q.uniform_value h₂ hj).tendsto_at hz
  have hc := (q.uniform_column h₂ hj).tendsto_at hz
  have hm := jetDomain_mem q.force.order q.force.entry q.chain.parameter.1 hx
  constructor
  · have ht := ((hv.sub hp).add_const (rankTail p e S j pde x)).sub_const
      (lifted S e pde x-prefixMap p e S j pde x)
    rw [add_sub_cancel_left] at ht
    refine ht.congr' ?_
    · filter_upwards [eventually_ge_atTop j] with n hn
      have he := congrFun (lift_prefix_difference p S e hj hn) x
      simp only [Pi.sub_apply,Pi.add_apply] at he
      linear_combination (norm := abel) -he
  · have ht := ((hd.sub hc).add_const (fderiv ℝ (rankTail p e S j pde) x)).sub_const
      (fderiv ℝ (lifted S e pde) x-fderiv ℝ (prefixMap p e S j pde) x)
    rw [add_sub_cancel_left] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    linear_combination (norm := abel) -q.derivative_difference h hj hn hm

end BandRank

end FoldManifolds
