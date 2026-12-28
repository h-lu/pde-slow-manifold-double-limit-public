module
public import Solution.Paths.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiability of the actual mixed fixed point map
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H D τ t a : ℝ}
  {Z Y F G : Path} {v w : StepPath p e}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {x : V}
  {T X₀ : V → ℝ} {B W₀ : V → Path}

theorem shiftIntegral (hs : past p e ≤ last p e) (h₀ : 0 ∈ stepInterval p e)
    (τ : ℝ) (j : ℕ) (x : ℝ) (v : StepPath p e) (t : stepInterval p e) :
    greenCL hs j h₀ (x-readIntegral hs j τ v,v) t =
      mixedInverse p e τ j x (extendPath hs v) t.val := by
  have hc := readSlow_continuous hs j v
  have hu := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 τ) (hc.intervalIntegrable τ t.val)
  have hh : x - readIntegral hs j τ v + (∫ r in 0..t.val, readSlow hs j v r) =
      x + ∫ r in τ..t.val, readSlow hs j v r := by
    rw [readIntegral_apply,← hu]; ring
  change linearMixed p e (past p e) (last p e) 0 j (x-readIntegral hs j τ v)
    (extendPath hs v) t.val = _
  unfold mixedInverse linearMixed
  simp only [readSlow] at hh
  rw [hh]

theorem ForceJets.mixMap_formula (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hs : past p e ≤ last p e) (h₀ : 0 ∈ stepInterval p e)
    (hz : ContinuousOn Z (stepInterval p e)) (n : ℕ) (τ : ℝ) (j : ℕ) (x : ℝ)
    (v : StepPath p e) :
    let f := incrementRhs p n e τ j (pathOf p e Z) v
    mixMap hs n τ j Z x v = greenCL hs j h₀ (x-readIntegral hs j τ f,f) := by
  intro f
  refine ContinuousMap.ext fun t => ?_
  rw [mixMap_eval _ _ (h.stepForcing_continuous he hs n τ j hz _),shiftIntegral]
  rw [show extendPath hs f = _ from h.incrementRhs_ext he hs hz n τ j v]

theorem StepGate.zero {L R : ℝ} (g : StepGate p e j L R H D) : 0 ∈ stepInterval p e :=
  g.observe (left_mem_Icc.mpr (by have := g.entry; have := g.ep; unfold horizon; positivity))

namespace ForceJets
variable (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
  (g : StepGate p e j (forceLip p l b C) (remoteBase p l b C e) H D)
  (ht : ContDiffAt ℝ 1 T x) (hx : ContDiffAt ℝ 1 X₀ x)
  (hb : ContDiffAt ℝ 1 (fun z => pathOf p e (B z)) x)
  (hz : ∀ᶠ z in 𝓝 x, ContinuousOn (B z) (stepInterval p e))
include h he g ht hx hb hz

omit [CompleteSpace V] in
theorem mixMap_smooth (n : ℕ) (v : StepPath p e) :
    ContDiffAt ℝ 1 (Function.uncurry (fun z => mixMap g.span n (T z) j (B z) (X₀ z))) (x,v) := by
  let Y := fun z : V × StepPath p e => incrementRhs p n e (T z.1) j (pathOf p e (B z.1)) z.2
  let Q := fun z : V × StepPath p e => T z.1
  let G := fun z : V × StepPath p e => pathOf p e (B z.1)
  let R := fun z : V × StepPath p e => X₀ z.1
  have hq : ContDiffAt ℝ 1 Q (x,v) := ht.comp (x,v) contDiffAt_fst
  have hr : ContDiffAt ℝ 1 R (x,v) := hx.comp (x,v) contDiffAt_fst
  have hg : ContDiffAt ℝ 1 G (x,v) := hb.comp (x,v) contDiffAt_fst
  have hy : ContDiffAt ℝ 1 Y (x,v) :=
    h.incrementRhs_smooth (T := Q) (B := G) (W₀ := Prod.snd)
      he (by linarith [g.parameter.2]) hq hg contDiffAt_snd n j
  let A := fun z : V × StepPath p e => readIntegral g.span j (Q z) (Y z)
  have ha : ContDiffAt ℝ 1 A (x,v) :=
    (readIntegral_smooth g.span j).contDiffAt.comp (x,v) (hq.prodMk hy)
  let r := fun z : V × StepPath p e => greenCL g.span j g.zero (R z - A z,Y z)
  have h₀ : ContDiffAt ℝ 1 r (x,v) :=
    (greenCL g.span j g.zero).contDiff.contDiffAt.comp (x,v) ((hr.sub ha).prodMk hy)
  refine h₀.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto (x,v)).eventually hz] with z hs
  exact h.mixMap_formula he g.span g.zero hs n (T z.1) j (X₀ z.1) z.2

end ForceJets

theorem CutDomain.uniform_iterate (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (g : StepGate p e j (forceLip p l b C) (remoteBase p l b C e) H D) :
    ∃ m : ℕ, ∀ τ ∈ stepInterval p e, ∀ Z : Path, ContinuousOn Z (stepInterval p e) →
      ∀ n x, ContractingWith (1/2) ((mixMap g.span n τ j Z x)^[m]) := by
  have hm := geometric_zero.const_mul (4*H/otherWeight D j)
  rw [mul_zero] at hm
  obtain ⟨m,hm'⟩ := (hm.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨m,fun τ hτ Z hz n x => ⟨by norm_num,LipschitzWith.of_dist_le_mul fun y w => ?_⟩⟩
  rw [dist_eq_norm,dist_eq_norm]
  have hp := g.weight_other.1
  have hh := h.iterate_bound he g hτ hz n x y w m
  refine (g.path_norm hτ (by positivity) hh).trans ?_
  push_cast
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hm' (norm_nonneg _))

end FoldManifolds
