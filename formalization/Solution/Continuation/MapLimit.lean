module
public import Solution.Continuation.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consistency of the mixed map and its fixed point in the rank limit
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t : ℝ} {A B : ι → Path}
  {Y Z : Path} {s : ι → ℝ}
variable {l n j : ℕ} {K b C M H N δ τ : ℝ} {r : ι → ℕ} {x y : E} {u : ι → E}
variable {U V G G' : ι → Path} {P F : Path} {a R ε : ℝ}
variable {d : ι → ℝ} {v w : StepPath p e} {W : ι → StepPath p e}

theorem conjugate_limit (hs : Tendsto s φ (𝓝 τ)) (hw : Tendsto W φ (𝓝 w)) (a : ℝ) :
    Tendsto (fun i => conjugate p e a (s i) (W i)) φ (𝓝 (conjugate p e a τ w)) :=
  (hs.const_mul a).neg.rexp.smul
    (((reweightCL _ _ a).continuous.tendsto _).comp hw)

theorem ForceJets.incrementRhs_limit (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (hr : Tendsto r φ atTop) (hs : Tendsto s φ (𝓝 τ))
    (hw : Tendsto W φ (𝓝 w)) (hv : ∀ t, fluc pde (v t)) (j : ℕ) :
    Tendsto (fun i => incrementRhs p (r i) e (s i) j (W i) (projectedPath p e (r i) v)) φ
      (𝓝 (incrementRhs p pde e τ j w v)) :=
  conjugate_limit hs ((rank_pathRhs h he hr
    (hw.add (conjugate_limit hs (projectedPath_limit hr hv) _))).sub
      (rank_pathRhs h he hr hw)) _

theorem ForceJets.bandMap_limit (h : ForceJets p l K b C M) (he : e ∈ Ioc 0 p.b)
    (g : BandGate p e j (forceLip p l b C) (remoteBase p l b C e) H N)
    (hr : Tendsto r φ atTop) (hs : Tendsto s φ (𝓝 τ)) (hd : Tendsto d φ (𝓝 a))
    (hA : ∀ᶠ i in φ, ContinuousOn (A i) (stepInterval p e))
    (hc : ContinuousOn Z (stepInterval p e)) (hz : PathLimit p e φ A Z)
    (hv : ∀ t, fluc pde (v t)) :
    Tendsto (fun i => bandMap g.span (r i) (s i) j (A i) (d i) v) φ
      (𝓝 (mixMap g.span pde τ j Z a v)) := by
  have hx := h.incrementRhs_limit he hr hs (hz.pathOf hA hc) hv j
  have hy := (readIntegral_smooth g.span j).continuous.continuousAt.tendsto.comp
    (hs.prodMk_nhds hx)
  rw [h.mixMap_formula he g.span g.zero hc]
  refine (((greenCL g.span j g.zero).continuous.tendsto _).comp
    ((hd.sub hy).prodMk_nhds hx)).congr' ?_
  filter_upwards [hA] with i hi
  exact (h.mixMap_formula he g.span g.zero hi _ _ _ _ _).symm

theorem ResolventBound.fixed_limit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ι → X → X} {c : ℝ} {f : ι → X} {z : X}
    (hb : ∀ᶠ i in φ, ResolventBound (T i) c) (hf : ∀ᶠ i in φ, T i (f i) = f i)
    (ht : Tendsto (fun i => T i z) φ (𝓝 z)) : Tendsto f φ (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul c
  rw [mul_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hb,hf] with i hi he
  have hu := hi.bound 1 (right_mem_Icc.mpr zero_le_one) (f i) z
  rwa [resolventMap,resolventMap,he,one_smul,one_smul,sub_self,zero_sub,norm_neg,norm_sub_rev z] at hu

end FoldManifolds

