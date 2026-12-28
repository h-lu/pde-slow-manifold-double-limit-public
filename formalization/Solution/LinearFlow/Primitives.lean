module
public import Solution.LinearFlow.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time primitives and the initial compatibility condition on the Fourier rows
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {B B' : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup B'] [NormedSpace ℝ B'] {l u t d : ℝ} {z v : ℝ → B}

structure TimeCurve (l u : ℝ) (z v : ℝ → B) : Prop where
  value : ContinuousOn z (Icc l u)
  speed : ContinuousOn v (Icc l u)
  derive : ∀ t ∈ Ioo l u, HasDerivAt z (v t) t

theorem TimeCurve.map (h : TimeCurve l u z v) (a : B →L[ℝ] B') :
    TimeCurve l u (a ∘ z) (a ∘ v) :=
  ⟨a.continuous.comp_continuousOn h.value,a.continuous.comp_continuousOn h.speed,
    fun _ ht => a.hasFDerivAt.comp_hasDerivAt _ (h.derive _ ht)⟩

theorem TimeCurve.sub {y f : ℝ → B} (h : TimeCurve l u z v) (h' : TimeCurve l u y f) :
    TimeCurve l u (z-y) (v-f) :=
  ⟨h.value.sub h'.value,h.speed.sub h'.speed,fun _ ht => (h.derive _ ht).sub (h'.derive _ ht)⟩

variable [CompleteSpace B]

theorem TimeCurve.ftc (h : TimeCurve l u z v) (ht : t ∈ Icc l u) :
    (∫ r in l..t, v r) = z t-z l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (h.value.mono (Icc_subset_Icc_right ht.2)) (fun r hr => h.derive r ⟨hr.1,hr.2.trans_le ht.2⟩)
    ((h.speed.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)

theorem TimeCurve.norm {g : ℝ → ℝ} (h : TimeCurve l u z v) (hg : ContinuousOn g (Icc l u))
    (hi : ∀ t ∈ Icc l u, ‖v t‖ ≤ g t) (ht : t ∈ Icc l u) :
    ‖z t-z l‖ ≤ ∫ r in l..t, g r := by
  rw [← h.ftc ht]
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun r hr =>
    hi r (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hr)))
      ((hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)

theorem TimeCurve.primitive (hl : l ≤ u) (hv : ContinuousOn v (Icc l u)) (x : B) :
    TimeCurve l u (fun t => x+∫ r in l..t, v r) v := by
  have hu : ContinuousOn v (uIcc l u) := by rwa [uIcc_of_le hl]
  have hc := intervalIntegral.continuousOn_primitive_interval (hu.integrableOn_uIcc (μ := volume))
  rw [uIcc_of_le hl] at hc
  refine ⟨continuousOn_const.add hc,hv,fun t ht => HasDerivAt.const_add _ ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((hv.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hv.mono Ioo_subset_Icc_self) t ht)
    (hv.continuousAt (Icc_mem_nhds ht.1 ht.2))

omit [CompleteSpace B] in
theorem TimeCurve.of_eq {y : ℝ → B} (h : TimeCurve l u z v) (he : EqOn y z (Icc l u)) :
    TimeCurve l u y v :=
  ⟨h.value.congr he,h.speed,fun _ ht => (h.derive _ ht).congr_of_eventuallyEq
    (he.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))⟩

theorem Heat.antiderivative {z v g f : ℝ → ℝ}
    (hv : Heat d l u v f) (hz : TimeCurve l u z v) (hg : TimeCurve l u g f)
    (hi : v l = -d*z l + g l) : Heat d l u z g := by
  apply heat_of_ode hz.value hg.value
  intro t ht
  have ha : ContinuousOn (fun r => -d*z r+g r-v r) (Icc l u) :=
    ((hz.value.const_mul _).add hg.value).sub hz.speed
  have he : (∫ _ in l..t, (0:ℝ)) = (-d*z t + g t - v t) - (-d*z l+g l-v l) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (ha.mono (Icc_subset_Icc_right ht.2.le)) (fun r hr => ?_) intervalIntegrable_const
    have hr' : r ∈ Ioo l u := ⟨hr.1,hr.2.trans ht.2⟩
    simpa only [sub_self] using! (((hz.derive r hr').const_mul (-d)).add
      (hg.derive r hr')).sub (hv.ode hg.speed hr')
  rw [hi,sub_self,sub_zero,intervalIntegral.integral_zero] at he
  rw [sub_eq_zero.mp he.symm]
  exact hz.derive t ht

variable {p : Data} {n : ℕ} {e : ℝ} {Y F V G : Path}

def Compatible (p : Data) (e : ℝ) (x f v : E) :=
  ∀ j, v.fst j = -(μ p j)*x.fst j + f.fst j ∧
    v.snd j = -(e*μ p j)*x.snd j + f.snd j

theorem Evolution.antiderivative (hv : Evolution p n e l u V G) (hy : TimeCurve l u Y V)
    (hf : TimeCurve l u F G) (hi : Compatible p e (Y l) (F l) (V l)) :
    Evolution p pde e l u Y F := by
  refine ⟨hv.1,hy.value,hf.value,fun _ _ => ⟨P_pde _,P_pde _⟩,fun j => ?_⟩
  exact ⟨(hv.2.2.2.2 j).1.antiderivative (hy.map (fastRow j)) (hf.map (fastRow j)) (hi j).1,
    (hv.2.2.2.2 j).2.antiderivative (hy.map (slowRow j)) (hf.map (slowRow j)) (hi j).2⟩


end FoldManifolds
