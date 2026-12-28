module
public import Solution.Passage.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform transverse velocity barriers without shrinking either section
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {A V a v e δ : ℝ} {B : ℝ → ℝ}

theorem compact_uniform {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hc : IsCompact K) (y : Y) {P : X × Y → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,y), P z) :
    ∀ᶠ y' in 𝓝 y, ∀ x ∈ K, P (x,y') := by
  have hu : K ×ˢ {y} ⊆ interior {z | P z} := by
    rintro ⟨x,y'⟩ ⟨hx,hy⟩
    change y' = y at hy
    subst y'
    exact mem_interior_iff_mem_nhds.mpr (h _ hx)
  obtain ⟨U,V,_,hv,h₁,h₂,h₃⟩ := generalized_tube_lemma hc isCompact_singleton isOpen_interior hu
  filter_upwards [hv.mem_nhds (h₂ (mem_singleton _))] with y' hy' x hx
  exact interior_subset (h₃ (show (x,y') ∈ U ×ˢ V from ⟨h₁ hx,hy'⟩))

def velocityTest (p : Data) (a v δ e : ℝ) :=
  let x := (a,v,e)
  ContDiffAt ℝ 1 p.R.f x ∧ (p.R.f x = e*δ → 0 < fu p.R x*δ - fv p.R x) ∧
    (v ≤ -p.b/2 → δ < p.R.f x)

theorem ScalarSections.velocity_germ (h : ScalarSections p A V B) (hR : Admissible p.R)
    (ha : a ∈ Icc (-A) A) (hv : v ∈ Icc (-V) V) :
    ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((a,v),0,0), velocityTest p z.1.1 z.1.2 z.2.1 z.2.2 := by
  let X := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1,z.1.2,z.2.2)
  let y := ((a,v),(0:ℝ),(0:ℝ))
  obtain ⟨hf,he,hd⟩ := (h.graph _ ha).2.2.2 _ hv
  have hx : ContinuousAt X y := by unfold X; fun_prop
  have hs := hx.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))
  have hc : ContinuousAt (fun z => p.R.f (X z)) y := hf.continuousAt.comp (f := X) hx
  have h₁ : ∀ᶠ z in 𝓝 y, p.R.f (X z) = z.2.2*z.2.1 → 0 < fu p.R (X z)*z.2.1 - fv p.R (X z) := by
    by_cases hu : p.R.f (a,v,0) = 0
    · have hf' := (hf.continuousAt_fderiv (by simp)).comp (f := X) hx
      have hu' : ContinuousAt (fun z => fu p.R (X z)) y := hf'.clm_apply continuousAt_const
      have hv' : ContinuousAt (fun z => fv p.R (X z)) y := hf'.clm_apply continuousAt_const
      have hp : ContinuousAt (fun z => fu p.R (X z)*z.2.1 - fv p.R (X z)) y :=
        (hu'.mul (by fun_prop)).sub hv'
      exact (continuousAt_const.eventually_lt hp
        (by simpa only [X,y,mul_zero,zero_sub,neg_pos] using hd (he.mp hu))).mono fun _ ht _ => ht
    · have ht : ContinuousAt (fun z => p.R.f (X z) - z.2.2*z.2.1) y := hc.sub (by fun_prop)
      have hn := ht.eventually_ne (y := 0) (by simpa only [X,y,mul_zero,sub_zero] using hu)
      exact hn.mono fun _ heq h' => (heq (sub_eq_zero.mpr h')).elim
  have h₂ : ∀ᶠ z in 𝓝 y, z.1.2 ≤ -p.b/2 → z.2.1 < p.R.f (X z) := by
    rcases lt_or_ge (-p.b/2) v with hh|hh
    · have ht : ContinuousAt (fun z => z.1.2) y := by fun_prop
      exact (continuousAt_const.eventually_lt ht hh).mono fun _ hlt hle => (hlt.not_ge hle).elim
    · have ht : ContinuousAt (fun z => z.2.1) y := by fun_prop
      have hp := h.below ha hv (by linarith [h.nonneg hR ha,h.sections.1])
      exact (ht.eventually_lt hc hp).mono fun _ hlt _ => hlt
  exact hs.and (h₁.and h₂)

def velocityBox (p : Data) (A V δ e : ℝ) :=
  ∀ a ∈ Icc (-A) A, ∀ v ∈ Icc (-V) V, velocityTest p a v δ e

theorem ScalarSections.velocity (h : ScalarSections p A V B) (hR : Admissible p.R) :
    ∃ δ ∈ Ioo 0 (baseSlope p), ∀ᶠ e in 𝓝 (0:ℝ), velocityBox p A V δ e := by
  have hu := compact_uniform (isCompact_Icc.prod isCompact_Icc) ((0:ℝ),(0:ℝ))
    (P := fun z => velocityTest p z.1.1 z.1.2 z.2.1 z.2.2)
    (fun x hx => h.velocity_germ hR hx.1 hx.2)
  obtain ⟨δ,hδ,he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (baseSlope p) from
    Ioo_mem_nhdsGT h.sections.slope).and (hu.curry_nhds.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,hδ,he.mono fun _ ht a ha v hv => ht (a,v) ⟨ha,hv⟩⟩


end FoldManifolds

