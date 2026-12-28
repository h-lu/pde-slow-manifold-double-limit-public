module
public import Solution.Alignment.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverting the fast mean and comparing speeds under the resulting change of time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}

structure Rising (a b c : ℝ) (φ φ' : ℝ → ℝ) : Prop extends TimeCurve a b φ φ' where
  order : a ≤ b
  positive : 0 < c
  lower : ∀ t ∈ Icc a b, c ≤ φ' t

namespace Rising
variable (h : Rising a b c φ φ')
include h

theorem gain (hs : s ∈ Icc a b) (ht : t ∈ Icc s b) : c*(t-s) ≤ φ t-φ s := by
  rcases ht.1.eq_or_lt with rfl|hlt
  · simp
  have hi := Icc_subset_Icc hs.1 ht.2
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (h.value.mono hi)
    (fun x hx => h.derive x ⟨hs.1.trans_lt hx.1,hx.2.trans_le ht.2⟩)
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp ((h.lower _ (hi (Ioo_subset_Icc_self hv))).trans_eq hv')

theorem change : TimeChange a b (φ a) (φ b) φ := by
  refine ⟨h.order,h.value,fun s hs t ht hst => ?_,rfl,rfl⟩
  exact sub_pos.mp ((mul_pos h.positive (sub_pos.mpr hst)).trans_le (h.gain hs ⟨hst.le,ht.2⟩))

theorem restrict (ha : a ≤ s) (hb : t ≤ b) (ht : s ≤ t) : Rising s t c φ φ' :=
  ⟨h.toTimeCurve.restrict ha hb,ht,h.positive,fun _ hx => h.lower _ (Icc_subset_Icc ha hb hx)⟩

theorem pos (ht : t ∈ Icc a b) : 0 < φ' t := h.positive.trans_le (h.lower t ht)

theorem inverse :
    ∃ χ, TimeChange (φ a) (φ b) a b χ ∧ (∀ t ∈ Icc (φ a) (φ b), φ (χ t) = t) ∧
      ∀ t ∈ Ioo (φ a) (φ b), HasDerivAt χ (φ' (χ t))⁻¹ t := by
  obtain ⟨χ,hχ,he⟩ := h.change.inverse
  refine ⟨χ,hχ,he,fun t ht => ?_⟩
  have hi := hχ.inner ht
  have hg := Icc_mem_nhds ht.1 ht.2
  exact HasDerivAt.of_local_left_inverse (hχ.cont.continuousAt hg)
    (h.derive _ hi) (h.pos (Ioo_subset_Icc_self hi)).ne' (mem_of_superset hg (fun _ => he _))

theorem align (g : Rising a' b' c' ψ ψ') (hl : φ a = ψ a') (hr : φ b = ψ b') :
    ∃ χ, TimeChange a b a' b' χ ∧ (∀ t ∈ Icc a b, φ t = ψ (χ t)) ∧
      TimeCurve a b χ (fun t => φ' t/ψ' (χ t)) := by
  obtain ⟨ω₁,hω,he,hd⟩ := g.inverse
  rw [← hl,← hr] at hω he hd
  have hc := h.change.comp hω
  refine ⟨_,hc,fun t ht => (he _ (h.change.maps ht)).symm,hc.cont,
    h.speed.div (g.speed.comp hc.cont hc.maps) (fun _ ht => (g.pos (hc.maps ht)).ne'),?_⟩
  intro t ht
  rw [div_eq_mul_inv,mul_comm]
  exact (hd _ (h.change.inner ht)).comp t (h.derive _ ht)

end Rising

def meanSpeed (p : Data) (n : ℕ) (e : ℝ) (Y : Path) (t : ℝ) :=
  fastVelocity p n e Y t 0

namespace Flight
variable (h : Flight z a r D₀ ι e n Y t u)
include h

theorem third : 3*a/e ≤ t :=
  (div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le).trans h.left.le

theorem slow_age : 2*a/e ≤ 3*a/e :=
  div_le_div_of_nonneg_right (by linarith [h.age]) h.rate.le

theorem positive_start : 0 < 3*a/e := div_pos (by linarith [h.age]) h.rate

theorem in_range : 3*a/e ≤ u := h.third.trans h.exit.2.le

theorem velocity : TimeCurve (3*a/e) u (fastPath Y) (fastVelocity p n e Y) :=
  ((h.fast_curve q.domain (h.slow_age.trans h.in_range)).1.restrict h.slow_age le_rfl)

theorem rise : Rising (3*a/e) u (z.c*e) (aMean ∘ Y) (meanSpeed p n e Y) :=
  ⟨h.velocity.map (coeffCL 0),h.in_range,mul_pos z.positive h.rate,fun _ ht => (h.cone _ ht).1.le⟩

theorem speed_pos (hs : s ∈ Icc (3*a/e) u) : 0 < meanSpeed p n e Y s := h.rise.pos hs

theorem actual_mean (hs : s ∈ Icc (3*a/e) u) :
    meanSpeed p n e Y s = composeX p p.R.f e (Y s) 0 := by
  have hi := Icc_subset_Icc_left h.slow_age hs
  rw [meanSpeed,fastVelocity,Diffusion.diff_apply hi (fun _ ht => h.fast_rows q.domain ht)]
  simp [fastInput,P_apply,show keeps n 0 from by unfold keeps pde; omega]

end Flight

end FoldManifolds

