module
public import Solution.Recovery.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous convergence of paths and compact time intervals
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem compact_prod_eventually {ι X : Type} [TopologicalSpace X] {φ : Filter ι} {U : Set X}
    (hU : IsCompact U) {P : ι → X → Prop}
    (h : ∀ x ∈ U, ∀ᶠ z in φ ×ˢ 𝓝[U] x, P z.1 z.2) :
    ∀ᶠ i in φ, ∀ x ∈ U, P i x := by
  choose R hR V hV hv using fun x hx => eventually_prod_iff.mp (h x hx)
  obtain ⟨S,hS⟩ := hU.elim_nhdsWithin_subcover' (fun x hx => {z | V x hx z}) hV
  have hs : ∀ᶠ i in φ, ∀ x ∈ S, R x x.2 i :=
    (eventually_all_finset S).mpr (fun x _ => hR _ x.2)
  filter_upwards [hs] with i hi x hx
  obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (hS hx)
  exact hv _ z.2 (hi _ hz) hx'

theorem continuous_convergence_uniform {ι X G : Type} [TopologicalSpace X] [MetricSpace G]
    {φ : Filter ι} {U : Set X} {F : ι → X → G} {f : X → G} (hU : IsCompact U)
    (hf : ContinuousOn f U)
    (h : ∀ x ∈ U, Tendsto (fun z : ι × X => F z.1 z.2) (φ ×ˢ 𝓝[U] x) (𝓝 (f x))) :
    TendstoUniformlyOn F f φ U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine compact_prod_eventually hU (fun x hx => ?_)
  have h₁ := (hf x hx).tendsto.comp (tendsto_snd (f := φ))
  have hu := h₁.dist (h x hx)
  rw [dist_self] at hu
  exact hu.eventually (gt_mem_nhds hε)

variable {ι : Type} {φ : Filter ι} {p : Data} {e t : ℝ} {A B : ι → Path}
  {Y Z : Path} {s : ι → ℝ}

/-- Joint convergence in the approximation index and a possibly moving time. -/
def PathLimit (p : Data) (e : ℝ) (φ : Filter ι) (A : ι → Path) (Y : Path) :=
  ∀ t ∈ stepInterval p e, Tendsto (fun z : ι × ℝ => A z.1 z.2)
    (φ ×ˢ 𝓝[stepInterval p e] t) (𝓝 (Y t))

namespace PathLimit

theorem const (h : ContinuousOn Y (stepInterval p e)) : PathLimit p e φ (fun _ => Y) Y :=
  fun _ ht => (h _ ht).tendsto.comp tendsto_snd

theorem of_uniform (h : ContinuousOn Y (stepInterval p e))
    (hu : ∀ ε > 0, ∀ᶠ i in φ, ∀ t ∈ stepInterval p e, ‖A i t - Y t‖ ≤ ε) :
    PathLimit p e φ A Y := by
  intro t ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl := (h t ht).tendsto.comp (tendsto_snd (f := φ))
  filter_upwards [tendsto_fst.eventually (hu (ε/2) (half_pos hε)),
    tendsto_snd.eventually self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hl) _ (half_pos hε)] with z hz hz' hd
  have hz'' : dist (A z.1 z.2) (Y z.2) ≤ ε/2 := by rw [dist_eq_norm]; exact hz _ hz'
  exact (dist_triangle _ (Y z.2) _).trans_lt
    ((add_lt_add_of_le_of_lt hz'' hd).trans_eq (add_halves ε))

theorem uniform (h : PathLimit p e φ A Y) (hc : ContinuousOn Y (stepInterval p e)) :
    TendstoUniformlyOn A Y φ (stepInterval p e) :=
  continuous_convergence_uniform isCompact_Icc hc h

theorem uniform_zero (h : PathLimit p e φ A 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in φ, ∀ t ∈ stepInterval p e, ‖A i t‖ ≤ ε := by
  have hu := Metric.tendstoUniformlyOn_iff.mp (h.uniform continuousOn_const) ε hε
  filter_upwards [hu] with i hi t ht
  simpa using (hi t ht).le

theorem eval (h : PathLimit p e φ A Y) (ht : t ∈ stepInterval p e)
    (hs : Tendsto s φ (𝓝 t)) (hm : ∀ᶠ i in φ, s i ∈ stepInterval p e) :
    Tendsto (fun i => A i (s i)) φ (𝓝 (Y t)) :=
  (h _ ht).comp (tendsto_id.prodMk (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs hm))

theorem fixed (h : PathLimit p e φ A Y) (ht : t ∈ stepInterval p e) :
    Tendsto (fun i => A i t) φ (𝓝 (Y t)) :=
  h.eval ht tendsto_const_nhds (Eventually.of_forall fun _ => ht)

theorem add (h : PathLimit p e φ A Y) (h' : PathLimit p e φ B Z) :
    PathLimit p e φ (fun i => A i+B i) (Y+Z) := fun _ ht => (h _ ht).add (h' _ ht)

theorem sub (h : PathLimit p e φ A Y) (h' : PathLimit p e φ B Z) :
    PathLimit p e φ (fun i => A i-B i) (Y-Z) := fun _ ht => (h _ ht).sub (h' _ ht)

theorem congr (h : PathLimit p e φ A Y) (he : ∀ᶠ i in φ, EqOn (A i) (B i) (stepInterval p e))
    (hy : EqOn Y Z (stepInterval p e)) : PathLimit p e φ B Z := by
  intro t ht
  rw [← hy ht]
  refine (h t ht).congr' ?_
  filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually self_mem_nhdsWithin]
    with z hz ht'
  exact hz ht'

end PathLimit


theorem PathLimit.of_estimate (h : ContinuousOn Y (stepInterval p e))
    {C : ℝ} (hu : ∀ ε > 0, ∀ᶠ i in φ, ∀ t ∈ stepInterval p e, ‖A i t - Y t‖ ≤ C*ε) :
    PathLimit p e φ A Y := by
  apply of_uniform h
  intro ε hε
  have hc : 0 < |C|+1 := by positivity
  have ha := div_pos hε hc
  filter_upwards [hu _ ha] with i hi r hr
  apply (hi r hr).trans
  exact (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    ha.le).trans_eq (mul_div_cancel₀ _ hc.ne')


end FoldManifolds
