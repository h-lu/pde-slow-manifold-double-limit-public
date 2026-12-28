module
public import Solution.Dynamics.Volterra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence on the full time interval for every retained extended initial condition
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {l u e K b C : ℝ} {p : Data} {n m : ℕ} {y : E}

def clippedForcing (h : l ≤ u) (g : ℝ → E → E) (x : OnTime l u) : Path :=
  fun t => let a := projIcc l u h t; g a.val (x a)

theorem clippedForcing_continuous (h : l ≤ u) {g : ℝ → E → E}
    (hg : ContinuousOn (Function.uncurry g) (Icc l u ×ˢ univ)) (x : OnTime l u) :
    Continuous (clippedForcing h g x) := by
  exact hg.comp_continuous (f := fun t => ((projIcc l u h t).val,x (projIcc l u h t)))
    ((continuous_subtype_val.comp continuous_projIcc).prodMk
      (x.continuous.comp continuous_projIcc)) fun _ => ⟨Subtype.property _,trivial⟩

theorem exists_duhamel (p : Data) (e : ℝ) (h : l ≤ u) {g : ℝ → E → E}
    (hg : ContinuousOn (Function.uncurry g) (Icc l u ×ˢ univ))
    (hK : 0 ≤ K) (hk : ∀ t ∈ Icc l u, ∀ x y, ‖g t x - g t y‖ ≤ K * ‖x-y‖) (y : E) :
    ∃ F : Path, Continuous F ∧ ∀ t ∈ Icc l u, F t = g t (duhamel p e l y F t) := by
  let f := clippedForcing h g
  have hc (x : OnTime l u) : Continuous (f x) := clippedForcing_continuous h hg x
  let T : OnTime l u → OnTime l u := fun x => ⟨fun t => duhamel p e l y (f x) t.val,
    (duhamel_continuous p e l y (hc x)).comp continuous_subtype_val⟩
  have hm (x z : OnTime l u) (A : ℝ) (hA : 0 ≤ A)
      (hx : ∀ t : Icc l u, ‖x t-z t‖ ≤ Real.exp (volterraRate K*t.val)*A) (t : Icc l u) :
      ‖T x t - T z t‖ ≤ majorant K A t.val := by
    apply duhamel_weighted p e y t.property.1 (hc x) (hc z) hA
    intro r hr
    have hr' := Icc_subset_Icc_right t.property.2 hr
    simp only [f,clippedForcing,projIcc_of_mem h hr']
    exact (hk r hr' _ _).trans (mul_le_mul_of_nonneg_left (hx ⟨r,hr'⟩) hK)
  obtain ⟨x,hx⟩ := volterra_fixed T hm
  refine ⟨f x,hc x,fun t ht => ?_⟩
  change clippedForcing h g x t = g t (T x ⟨t,ht⟩)
  simp only [clippedForcing,projIcc_of_mem h ht,hx]

theorem CutDomain.solve (h : CutDomain p m K b C) (he : e ∈ Ioc 0 p.b)
    (hu : l ≤ u) (hI : Icc l u ⊆ Icc (past p e) (last p e)) (hy : fluc n y) :
    ∃ Y, Continuous Y ∧ Y l = y ∧ Extended p n e l u Y ∧
      ∀ Z, Extended p n e l u Z → Z l = y → EqOn Z Y (Icc l u) := by
  have hc := (h.force_continuous he n).mono (prod_mono hI (Subset.refl _))
  obtain ⟨F,hF,hr⟩ := exists_duhamel p e hu (g := cutForce p n e) hc h.lip_nonneg
    (fun t ht => h.strong he (hI ht) n) y
  let Y := duhamel p e l y F
  have hf (r : ℝ) (hs : r ∈ Icc l u) : fluc n (F r) := by
    rw [hr _ hs]; exact cutForce_fluc _ _ _ _ _
  have hY : Extended p n e l u Y := by
    refine ⟨F,duhamel_evolution p he.1.le hu hy hF hf,fun r hs =>
      ⟨duhamel_fluc p he.1.le hy hF hf hs,?_⟩⟩
    rw [hr _ hs]
    exact cutForce_rhs (h.regular he (hI hs) _) _
  have h₀ : Y l = y := duhamel_initial _ _ _ _ _
  exact ⟨Y,duhamel_continuous _ _ _ _ hF,h₀,hY,fun Z hZ hz =>
    hZ.unique h.order h.length h.cutoff h.scale he.1.le hY (hz.trans h₀.symm)⟩

theorem CutDomain.full_interval (h : CutDomain p m K b C) (he : e ∈ Ioc 0 p.b)
    (hy : fluc n y) : ∃ Y, Y (past p e) = y ∧ Extended p n e (past p e) (last p e) Y := by
  have hl : past p e ≤ last p e :=
    (past_bounds p h.order e).2.le.trans
      (div_nonneg (mul_nonneg (by norm_num) h.entry.le) he.1.le)
  obtain ⟨Y,_,hi,hY,_⟩ := h.solve he hl (Subset.refl _) hy
  exact ⟨Y,hi,hY⟩


end FoldManifolds

