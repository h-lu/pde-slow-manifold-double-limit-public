module
public import Solution.Shadow.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform family of mixed boundary problems for the actual reaction pair
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}
variable {A : ℝ → E → E} {I : X → X} {V : ℝ → Twin} {x₁ x₂ : Twin}
variable {γ : ℝ} {k : Critical} {z₀ : W}

def shadowCost (p : Data) (l : ℕ) (b C σ : ℝ) := σ⁻¹*(2*feedbackCost p l b C)

structure Adjustment (p : Data) (l : ℕ) (K b C M a L H σ R : ℝ) : Prop where
  force : ForceJets p l K b C M
  scale : 0 < a
  shift : 10*a ≤ L
  weight : σ ∈ Ioc 0 1
  radius : 0 < R
  graph : R ≤ p.r/4
  slope : H*σ ≤ a/L
  load : feedbackCost p l b C*σ ≤ a
  margin : partialCost p l b C*(3*R) ≤ a/2

theorem ForceJets.adjustment (h : ForceJets p l K b C M) (ha : 0 < a)
    (hL : 10*a ≤ L) (hr : 0 < p.r) (hH : 0 < H) :
    ∃ σ R, Adjustment p l K b C M a L H σ R := by
  have hl : 0 < L := by linarith
  have hc := feedbackCost_pos p l b C
  let σ := min 1 (min (a/L/H) (a/feedbackCost p l b C))
  have hσ : 0 < σ := by unfold σ; positivity
  have h₁ : ∀ᶠ R in 𝓝[>] (0:ℝ), partialCost p l b C*(3*R) ≤ a/2 :=
    ((show Continuous (fun R : ℝ => partialCost p l b C*(3*R)) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using half_pos ha))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨R,hR,hR'⟩ := (h₁.and (show ∀ᶠ R in 𝓝[>] (0:ℝ), R ∈ Ioc 0 (p.r/4) from
    Ioc_mem_nhdsGT (by positivity))).exists
  refine ⟨σ,R,h,ha,hL,⟨hσ,min_le_left _ _⟩,hR'.1,hR'.2,?_,?_,hR⟩
  · rw [mul_comm]; exact (le_div_iff₀ hH).mp ((min_le_right _ _).trans (min_le_left _ _))
  · rw [mul_comm]; exact (le_div_iff₀ hc).mp ((min_le_right _ _).trans (min_le_right _ _))

structure AdjustmentStep (p : Data) (l : ℕ) (K b C M a L H σ R e α : ℝ) : Prop extends
    Adjustment p l K b C M a L H σ R where
  parameter : e ∈ Ioc 0 p.b
  small : C*e ≤ a/2
  split : ShadowScale p e a L (shadowCost p l b C σ) α

theorem Adjustment.cost_pos (q : Adjustment p l K b C M a L H σ R) :
    0 < shadowCost p l b C σ :=
  mul_pos (inv_pos.mpr q.weight.1) (mul_pos (by norm_num) (feedbackCost_pos _ _ _ _))

theorem Adjustment.steps (q : Adjustment p l K b C M a L H σ R) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ α, AdjustmentStep p l K b C M a L H σ R e α := by
  have h₁ : ∀ᶠ e in 𝓝[>] (0:ℝ), C*e ≤ a/2 :=
    ((show Continuous (fun e : ℝ => C*e) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using half_pos q.scale))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h₁,Ioc_mem_nhdsGT q.force.entry,
    shadow_scale q.force.length q.scale q.shift q.cost_pos] with e he he' hi
  obtain ⟨α,ha⟩ := hi
  exact ⟨α,q,he',he,ha⟩

theorem AdjustmentStep.problem (q : AdjustmentStep p l K b C M a L H σ R e α)
    (ht : Icc 0 T ⊆ stepInterval p e) (hY : Extended p n e 0 T Y)
    (hf : ∀ t ∈ Icc 0 T, Attracting p e a L R t (Y t))
    (hg : LipschitzEntrance p n e H m) (hw : w ∈ ballN n (p.r/4)) (u : X) :
    ShadowProblem p n e a L (shadowCost p l b C σ) α T R σ Y (mismatch n m w u) := by
  refine ⟨q.split,hY.evolution.1,q.radius,adjustedLoad_cont σ α q.force.toCutDomain
    q.parameter ht hY.continuous n L,fun t _ => ?_,fun t ht' _ hx _ hy => ?_,
    fun _ hx _ hy => hg.mismatch_lip hw q.weight q.slope q.graph u hx hy⟩
  · simp [adjustedLoad,packTrack,unpackTrack,offsetLoad,
      show pt 0 0 = 0 from rfl]
  · exact adjustedLoad_bounds q.weight q.scale q.split.alpha_pos.le ht'.1 q.shift
      (feedbackCost_pos _ _ _ _) q.load q.parameter.1
      (q.force.feedback q.parameter (ht ht') (hf t ht') q.radius
        (by linarith [q.small,q.margin]) n) hx hy

end FoldManifolds

