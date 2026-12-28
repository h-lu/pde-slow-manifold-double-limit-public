module
public import Solution.Delay.Clipped
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertical control on both sides of the critical graph
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {K b C M e t u v s r a c A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
variable {f g F G φ ψ Ω φ' ψ' : ℝ → ℝ} {α β γ Δ R₀ ι ρ D₃ D₄ T t₀ t₁ s₀ s₁ : ℝ}
variable {x y : X} {Y Z : Path} {z w z' : W}
variable {d : FrozenPlan p K} {a' b' : ℝ}

theorem ZeroPlan.signed (h : ZeroPlan d) :
    ∃ c > 0, ∃ δ ∈ Ioc 0 h.Z, ∀ n a, |a| < d.A → ∀ z, ‖z‖ < δ →
      ∀ v : ℝ, |v| ≤ d.V →
        (v ≤ d.B n (par a z) → c*(d.B n (par a z)-v) ≤ d.velocity n (par a z,v)) ∧
        (d.B n (par a z) ≤ v → d.velocity n (par a z,v) ≤ c*(d.B n (par a z)-v)) := by
  obtain ⟨M,hM,hj⟩ := d.velocity_jets
  obtain ⟨m,hm,hg⟩ := d.root_margin
  have h₁ : ∀ᶠ c in 𝓝 (0:ℝ), c*(2*d.V) < m/4 :=
    (show Continuous (fun c : ℝ => c*(2*d.V)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using (show (0:ℝ) < m/4 by positivity)))
  have h₂ : ∀ᶠ δ in 𝓝 (0:ℝ), M*δ < m/4 :=
    (show Continuous (fun δ : ℝ => M*δ) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using (show (0:ℝ) < m/4 by positivity)))
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨c,⟨hc,hc'⟩,hc₀⟩ := (((h₁.and (gt_mem_nhds (half_pos hm))).filter_mono
    nhdsWithin_le_nhds).and he).exists
  obtain ⟨δ,⟨hδ,hδ'⟩,hδ₀⟩ := (((h₂.and (gt_mem_nhds h.range.1)).filter_mono
    nhdsWithin_le_nhds).and he).exists
  have hδZ : δ < h.Z := hδ'
  have hcm : c < m/2 := hc'
  refine ⟨c,hc₀,δ,⟨hδ₀,hδZ.le⟩,fun n a ha z hz v hv => ?_⟩
  have hZ := (hz.trans hδZ).trans_le h.range.2
  let x := par a z
  have hx : x ∈ meanDomain d.A h.Z := ⟨ha,hz.trans hδZ⟩
  have hu := (h.root n).size _ hx
  have hu' := (h.root n).root _ hx
  have hi (s : ℝ) (hs : |s| ≤ d.V) : (x,s) ∈ speedDomain d.A d.V d.Z := ⟨ha.le,hZ,hs⟩
  have hd (s) (hs : s ∈ Icc (-d.V) d.V) :
      HasDerivAt (fun t => d.velocity n (x,t)) (verticalD (d.velocity n) (x,s)) s :=
    ((hj n).hasFDerivAt (hi s (abs_le.mpr hs))).comp_hasDerivAt s
      (f := fun t => (x,t)) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hm' (s) (hs : s ∈ Icc (-d.V) d.V) (hs' : |d.velocity n (x,s)| < m/4) :
      verticalD (d.velocity n) (x,s) < -c := by
    obtain ⟨h₃,h₄⟩ := d.velocity_close (hj n) ha.le hZ (abs_le.mpr hs)
    have h₅ := (mul_le_mul_of_nonneg_left hz.le hM).trans_lt hδ
    have h₆ := (abs_sub_abs_le_abs_sub (p.R.f (a,s,0)) (d.velocity n (x,s)))
    rw [abs_sub_comm] at h₆
    have h₇ := (le_max_iff.mp ((hg a (abs_le.mp ha.le)).2.2 s hs)).resolve_left (by
      unfold x at *; linarith)
    unfold x
    linarith [(abs_le.mp h₄).2]
  constructor
  · exact tilted_root (f := fun s => d.velocity n (x,s))
      (g := fun s => verticalD (d.velocity n) (x,s)) hd hm' hu.le hu' hc₀.le hc hv
  intro hvu
  have hh := tilted_root (f := fun s => -d.velocity n (x,-s))
    (g := fun s => verticalD (d.velocity n) (x,-s)) (m := m/4)
    (V := d.V) (u := -d.B n x) (v := -v) (c := c) (by
      intro s hs
      have hs' := (hd (-s) (abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hs))).comp s
        (hasDerivAt_id' s).neg
      simpa [Function.comp_def] using! hs'.neg) (by
      intro s hs hs'
      rw [abs_neg] at hs'
      exact hm' _ (abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hs)) hs')
    (by rw [abs_neg]; exact hu.le) (by rw [neg_neg,hu',neg_zero]) hc₀.le hc
    (by rwa [abs_neg]) (neg_le_neg hvu)
  rw [neg_neg] at hh
  change d.velocity n (x,v) ≤ c*(d.B n x-v)
  linarith

end FoldManifolds

