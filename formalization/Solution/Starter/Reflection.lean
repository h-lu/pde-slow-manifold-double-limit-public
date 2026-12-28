module
public import Solution.Starter.Surface
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection of a closed time strip with its endpoint derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {l u t a : ℝ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {z v : ℝ → B}

theorem hasDerivAt_of_away (hz : ContinuousAt z t) (hv : ContinuousAt v t)
    (hd : ∀ᶠ r in 𝓝[≠] t, HasDerivAt z (v r) r) : HasDerivAt z (v t) t := by
  let S := {r | HasDerivAt z (v r) r}
  have hs : S ∈ 𝓝[≠] t := hd
  have h : DifferentiableOn ℝ z S := fun _ hr =>
    (show HasDerivAt _ _ _ from hr).differentiableAt.differentiableWithinAt
  have h' {T : Set ℝ} (hT : T ⊆ {t}ᶜ) : Tendsto (deriv z) (𝓝[T] t) (𝓝 (v t)) := by
    apply (hv.continuousWithinAt (s := T)).tendsto.congr'
    filter_upwards [nhdsWithin_mono t hT hs] with r hr
    exact (show HasDerivAt z (v r) r from hr).deriv.symm
  have hn := hasDerivWithinAt_Ici_of_tendsto_deriv h hz.continuousWithinAt
    (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun _ hr => ne_of_gt hr) hs)
    (h' fun _ hr => ne_of_gt hr)
  have hp := hasDerivWithinAt_Iic_of_tendsto_deriv h hz.continuousWithinAt
    (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun _ hr => ne_of_lt hr) hs)
    (h' fun _ hr => ne_of_lt hr)
  simpa using hp.union hn

def mirroredTime (l u t : ℝ) := max l (min u t)
def reflectedTime (l u t : ℝ) := 2*mirroredTime l u t - t
def wider (l u : ℝ) := Ioo (2*l-u) (2*u-l)

def reflected (l u : ℝ) (z : ℝ → B) (t : ℝ) :=
  z (mirroredTime l u t) + z (mirroredTime l u t) - z (reflectedTime l u t)

theorem mirroredTime_cont (l u : ℝ) : Continuous (mirroredTime l u) := by
  unfold mirroredTime; fun_prop

theorem reflectedTime_cont (l u : ℝ) : Continuous (reflectedTime l u) := by
  unfold reflectedTime mirroredTime; fun_prop

theorem mirroredTime_mem (h : l ≤ u) (t : ℝ) : mirroredTime l u t ∈ Icc l u :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem mirroredTime_same (ht : t ∈ Icc l u) : mirroredTime l u t = t := by
  rw [mirroredTime,min_eq_right ht.2,max_eq_right ht.1]

theorem reflectedTime_same (ht : t ∈ Icc l u) : reflectedTime l u t = t := by
  rw [reflectedTime,mirroredTime_same ht,two_mul,add_sub_cancel_right]

omit [NormedSpace ℝ B] in
theorem reflected_same (ht : t ∈ Icc l u) (z : ℝ → B) : reflected l u z t = z t := by
  rw [reflected,mirroredTime_same ht,reflectedTime_same ht,add_sub_cancel_right]

theorem wider_mem (h : l < u) (ht : t ∈ Icc l u) : t ∈ wider l u :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem reflectedTime_mem (hl : l ≤ u) (ht : t ∈ wider l u) :
    reflectedTime l u t ∈ Icc l u := by
  rcases lt_or_ge t l with h|h
  · rw [reflectedTime,mirroredTime,max_eq_left ((min_le_right _ _).trans h.le)]
    exact ⟨by linarith,by linarith [ht.1]⟩
  rcases lt_or_ge u t with h'|h'
  · rw [reflectedTime,mirroredTime,min_eq_left h'.le,max_eq_right hl]
    exact ⟨by linarith [ht.2],by linarith⟩
  rw [reflectedTime_same ⟨h,h'⟩]
  exact ⟨h,h'⟩

theorem TimeCurve.reflected_side (h : TimeCurve l u z v) (ha : 2*a-t ∈ Ioo l u)
    (he : mirroredTime l u =ᶠ[𝓝 t] fun _ => a) :
    HasDerivAt (reflected l u z) (v (reflectedTime l u t)) t := by
  have hd := ((h.derive _ ha).scomp t ((hasDerivAt_id' t).const_sub (2*a))).const_sub (z a+z a)
  rw [reflectedTime,he.self_of_nhds]
  simp only [neg_smul,one_smul,neg_neg] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [he] with r hr
  simp only [reflected,reflectedTime,hr,Function.comp_apply]

theorem TimeCurve.reflected_derivative (h : TimeCurve l u z v) (hl : l < u) (ht : t ∈ wider l u) :
    HasDerivAt (reflected l u z) (v (reflectedTime l u t)) t := by
  have hc (f : ℝ → B) (hf : ContinuousOn f (Icc l u)) :
      ContinuousAt (fun r => f (reflectedTime l u r)) t :=
    (hf.comp (reflectedTime_cont l u).continuousOn (s := wider l u)
      (fun _ hr => reflectedTime_mem hl.le hr)).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hm := h.value.comp_continuous (mirroredTime_cont l u) (fun _ => mirroredTime_mem hl.le _)
  refine hasDerivAt_of_away ((hm.continuousAt.add hm.continuousAt).sub (hc z h.value))
    (hc v h.speed) ?_
  have hn (a : ℝ) : ∀ᶠ r in 𝓝[≠] t, r ≠ a := by
    by_cases ha : t = a
    · subst a; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds ha).filter_mono nhdsWithin_le_nhds
  filter_upwards [hn l,hn u,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with r hr hr' hrw
  rcases lt_or_gt_of_ne hr with hi|hi
  · apply h.reflected_side (a := l) ⟨by linarith,by linarith [hrw.1]⟩
    filter_upwards [gt_mem_nhds hi] with s hs
    exact max_eq_left ((min_le_right _ _).trans hs.le)
  rcases lt_or_gt_of_ne hr' with hj|hj
  · rw [reflectedTime_same ⟨hi.le,hj.le⟩]
    exact (h.derive r ⟨hi,hj⟩).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hi hj) fun _ hs => reflected_same hs z)
  apply h.reflected_side (a := u) ⟨by linarith [hrw.2],by linarith⟩
  filter_upwards [lt_mem_nhds hj] with s hs
  rw [mirroredTime,min_eq_left hs.le,max_eq_right hl.le]


end FoldManifolds
