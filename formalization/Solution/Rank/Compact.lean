module
public import Solution.Rank.Induction
public import Solution.Tangent.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compactness in the fixed active directions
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

theorem active_units_compact (hj : 0 < j) :
    ∃ V : Set D, IsCompact V ∧ ∀ x : D, ‖x‖ = 1 → activeCL j x ∈ V := by
  let U := (activeCL j).toLinearMap.range
  have : FiniteDimensional ℝ U := active_range_finite hj
  have : ProperSpace U := FiniteDimensional.proper_real U
  refine ⟨_,(isCompact_closedBall (0:U) ‖activeCL j‖).image continuous_subtype_val,
    fun x hx => ⟨⟨_,(activeCL j).toLinearMap.mem_range_self x⟩,?_,rfl⟩⟩
  rw [mem_closedBall_zero_iff]
  change ‖activeCL j x‖ ≤ _
  exact ((activeCL j).le_opNorm x).trans_eq (by rw [hx,mul_one])

theorem PrefixJets.value_active (q : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
    (hj : J p e ≤ j) :
    evalPrefix p n e f j (activeCL j x) = evalPrefix p n e f j x := by
  unfold evalPrefix
  rw [show (activeCL j x).fst = x.fst by rw [active_apply,par_fst]]
  exact q.wide.support hx hj le_rfl (wide_step hx)

theorem PrefixJets.column_active (q : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
    (hj : J p e ≤ j) (v : D) :
    fderiv ℝ (evalPrefix p n e f j) x v =
      fderiv ℝ (evalPrefix p n e f j) (activeCL j x) (activeCL j v) := by
  have hd := ((q.smooth (active_mem hx j) j).differentiableAt one_ne_zero).hasFDerivAt.comp x
    (activeCL j).hasFDerivAt
  have he := hd.congr_of_eventuallyEq (f₁ := evalPrefix p n e f j) (by
    filter_upwards [(wide_open _ _).eventually_mem hx] with y hy
    exact (q.value_active hy hj).symm)
  exact DFunLike.congr_fun he.fderiv v

def prefixMap (p : Data) (e : ℝ) (S : Family) (j n : ℕ) : Chart :=
  evalPrefix p n e (S.m e n) j

def prefixJet (p : Data) (e : ℝ) (S : Family) (j n : ℕ) (z : D × D) :=
  fderiv ℝ (prefixMap p e S j n) z.1 z.2

namespace RankJets
variable (q : RankJets p l K b C M e H N δ R S T)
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

end RankJets

end FoldManifolds
