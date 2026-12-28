module
public import Solution.Spectral.Bessel
public import Solution.Dynamics.Heat
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact sets swept out by the physical fields of a mild solution
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {e l u : ℝ} {y : E} {Y : Path}

def values (p : Data) (e : ℝ) (y : E) (s : ℝ) :=
  (field p y.fst s,field p y.snd s,e)

def swept (p : Data) (e l u : ℝ) (Y : Path) :=
  (fun x : ℝ × ℝ => values p e (Y x.1) x.2) '' (Icc l u ×ˢ spatial p)

theorem swept_mem (p : Data) (e : ℝ) (Y : Path) {t s : ℝ} (ht : t ∈ Icc l u)
    (hs : s ∈ spatial p) : values p e (Y t) s ∈ swept p e l u Y :=
  ⟨(t,s),⟨ht,hs⟩,rfl⟩

theorem Mild.swept_smooth (h : Mild p n e l u Y) :
    ∀ v ∈ swept p e l u Y, ContDiffAt ℝ ∞ p.R.f v ∧ ContDiffAt ℝ ∞ p.R.g v := by
  obtain ⟨_,_,hs⟩ := h
  rintro _ ⟨⟨t,s⟩,⟨ht,ht'⟩,rfl⟩
  exact (hs t ht).1.2.2.2 s ht'

variable (hh : 1/2 < p.h) (hL : 0 < p.L)
include hh hL

theorem continuous_eval_field : Continuous (fun x : X × ℝ => field p x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Tendsto (fun y : X × ℝ => 2*‖weights p‖*‖y.1-x.1‖ +
      dist (field p x.1 y.2) (field p x.1 x.2)) (𝓝 x) (𝓝 0) := by
    have ht := (((continuous_const (y := 2*‖weights p‖)).mul (continuous_fst.sub
      (continuous_const (y := x.1))).norm).add
      (((continuous_field p hh hL x.1).comp continuous_snd).dist
        (continuous_const (y := field p x.1 x.2)))).tendsto x
    simpa [Function.comp_def, Pi.add_def, Pi.mul_def] using ht
  apply squeeze_zero (fun _ => dist_nonneg) _ hu
  intro y
  apply (dist_triangle _ (field p x.1 y.2) _).trans
  exact add_le_add (by rw [Real.dist_eq]; exact field_point_le p hh hL _ _ _) le_rfl

theorem values_continuous (e : ℝ) :
    Continuous (fun x : E × ℝ => values p e x.1 x.2) := by
  have hu := continuous_eval_field hh hL
  exact (hu.comp ((fastCL.continuous.comp continuous_fst).prodMk continuous_snd)).prodMk
    ((hu.comp ((slowCL.continuous.comp continuous_fst).prodMk continuous_snd)).prodMk
      continuous_const)

theorem values_at_continuous (e : ℝ) (y : E) : Continuous (values p e y) :=
  (values_continuous hh hL e).comp (continuous_const.prodMk continuous_id')

theorem Mild.swept_compact (h : Mild p n e l u Y) : IsCompact (swept p e l u Y) := by
  have hu := (values_continuous hh hL e).comp_continuousOn
    (h.continuous.prodMap (continuousOn_id (s := spatial p)))
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hu

theorem Regular.continuous_field (h : Regular p e y) :
    ContinuousOn (atField p p.R.f e y) (spatial p) ∧
    ContinuousOn (atField p p.R.g e y) (spatial p) := by
  have hc := (values_at_continuous hh hL e y).continuousOn (s := spatial p)
  exact ⟨fun s hs => (h.2.2.2 s hs).1.continuousAt.comp_continuousWithinAt (f := values p e y) (hc s hs),
    fun s hs => (h.2.2.2 s hs).2.continuousAt.comp_continuousWithinAt (f := values p e y) (hc s hs)⟩

omit hh hL in
theorem scalar_lipschitz_compact {F : Scalar} {V : Set (ℝ × ℝ × ℝ)} (hc : IsCompact V)
    (hf : ∀ x ∈ V, ContDiffAt ℝ ∞ F x) : ∃ K, LipschitzOnWith K F V := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  intro x hx
  obtain ⟨K,U,hU,hL⟩ := ((hf x hx).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩

theorem Mild.swept_lipschitz {Z : Path} (h : Mild p n e l u Y) (h' : Mild p n e l u Z) :
    let V := swept p e l u Y ∪ swept p e l u Z
    ∃ K K', LipschitzOnWith K p.R.f V ∧ LipschitzOnWith K' p.R.g V := by
  intro V
  have hc := (h.swept_compact hh hL).union (h'.swept_compact hh hL)
  have hs : ∀ v ∈ V, ContDiffAt ℝ ∞ p.R.f v ∧ ContDiffAt ℝ ∞ p.R.g v :=
    fun _ hv => hv.elim (h.swept_smooth _) (h'.swept_smooth _)
  obtain ⟨K,hK⟩ := scalar_lipschitz_compact hc fun x hx => (hs x hx).1
  obtain ⟨K',hK'⟩ := scalar_lipschitz_compact hc fun x hx => (hs x hx).2
  exact ⟨K,K',hK,hK'⟩


end FoldManifolds
