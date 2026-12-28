module
public import Solution.Fold.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A two-sided vertical residual estimate on the full scalar box
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


theorem negative_to_left {f : ℝ → ℝ} {l u x y : ℝ} (hc : ContinuousOn f (Icc l u))
    (hd : ∀ z ∈ Icc l u, f z = 0 → ∃ d < 0, HasDerivAt f d z)
    (hx : x ∈ Icc l u) (hz : f x = 0) (hy : y ∈ Icc l u) (hlt : y < x) : 0 < f y := by
  obtain ⟨d,hd₀,h₀⟩ := hd x hx hz
  obtain ⟨s,hs,hs'⟩ := ((hasDeriv_neg_left h₀ hd₀).and
    (show ∀ᶠ s in 𝓝[<] x, s ∈ Ioo y x from Ioo_mem_nhdsLT hlt)).exists
  rw [hz] at hs
  have hI : Icc y s ⊆ Icc l u := Icc_subset_Icc hy.1 (hs'.2.le.trans hx.2)
  by_contra! hn
  obtain ⟨t,ht,hh⟩ := intermediate_value_Icc hs'.1.le (hc.mono hI) ⟨hn,hs.le⟩
  exact (ht.2.trans_lt hs'.2).ne (negative_zero_unique hc hd (hI ht) hh hx hz)

/-- Tilting the zero test controls the whole distance to the root. It suffices to
bound the derivative where the residual is small. -/
theorem tilted_root {f g : ℝ → ℝ} {V c m u : ℝ}
    (hd : ∀ v ∈ Icc (-V) V, HasDerivAt f (g v) v)
    (hm : ∀ v ∈ Icc (-V) V, |f v| < m → g v < -c)
    (hu : |u| ≤ V) (he : f u = 0) (hp : 0 ≤ c) (hc : c*(2*V) < m)
    {v : ℝ} (hv : |v| ≤ V) (hvu : v ≤ u) : c*(u-v) ≤ f v := by
  let F := fun v => f v-c*(u-v)
  have hD (v) (hv : v ∈ Icc (-V) V) : HasDerivAt F (g v+c) v := by
    simpa using! (hd v hv).fun_sub (((hasDerivAt_id' v).const_sub u).const_mul c)
  have hn (v) (hv : v ∈ Icc (-V) V) (hz : F v = 0) : ∃ d < 0, HasDerivAt F d v := by
    have hb : |u-v| ≤ 2*V := (abs_sub _ _).trans (by linarith [abs_le.mpr hv])
    have ha : |f v| < m := by
      rw [sub_eq_zero.mp hz,abs_mul,abs_of_nonneg hp]
      exact (mul_le_mul_of_nonneg_left hb hp).trans_lt hc
    exact ⟨_,by linarith [hm v hv ha],hD _ hv⟩
  rcases hvu.eq_or_lt with rfl|hlt
  · simp [he]
  · exact sub_nonneg.mp (negative_to_left
      (fun z hz => (hD z hz).continuousAt.continuousWithinAt) hn (abs_le.mp hu)
      (by simp [F,he]) (abs_le.mp hv) hlt).le

variable {p : Data} {K : ℝ} {d : FrozenPlan p K}
namespace ZeroPlan
variable (h : ZeroPlan d)

/-- The same slope constants work for all projections and every vertical point
below the zero. No sign assumption on the derivative away from the zero is needed. -/
theorem residual :
    ∃ c > 0, ∃ C > 0, ∃ δ ∈ Ioc 0 h.Z, ∀ n a, |a| < d.A → ∀ z, ‖z‖ < δ →
    ∀ v : ℝ, |v| ≤ d.V → v ≤ d.B n (par a z) →
      d.velocity n (par a z,v) ∈ Icc (c*(d.B n (par a z)-v)) (C*(d.B n (par a z)-v)) := by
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
  refine ⟨c,hc₀,M+1,by positivity,δ,⟨hδ₀,hδZ.le⟩,fun n a ha z hz v hv hvu => ?_⟩
  have hZ := (hz.trans hδZ).trans_le h.range.2
  let x := par a z
  have hx : x ∈ meanDomain d.A h.Z := ⟨ha,hz.trans hδZ⟩
  have hu := (h.root n).size _ hx
  have hu' := (h.root n).root _ hx
  have hi (s : ℝ) (hs : |s| ≤ d.V) : (x,s) ∈ speedDomain d.A d.V d.Z := ⟨ha.le,hZ,hs⟩
  constructor
  · refine tilted_root (f := fun s => d.velocity n (x,s))
      (g := fun s => verticalD (d.velocity n) (x,s)) ?_ ?_ hu.le hu' hc₀.le hc hv hvu
    · exact fun s hs => ((hj n).hasFDerivAt (hi s (abs_le.mpr hs))).comp_hasDerivAt s
        (f := fun t => (x,t)) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    · intro s hs hs'
      obtain ⟨h₃,h₄⟩ := d.velocity_close (hj n) ha.le hZ (abs_le.mpr hs)
      have h₅ := (mul_le_mul_of_nonneg_left hz.le hM).trans_lt hδ
      have h₆ := (abs_sub_abs_le_abs_sub (p.R.f (a,s,0)) (d.velocity n (x,s)))
      rw [abs_sub_comm] at h₆
      have h₇ := (le_max_iff.mp ((hg a (abs_le.mp ha.le)).2.2 s hs)).resolve_left (by
        unfold x at *; linarith)
      unfold x
      linarith [(abs_le.mp h₄).2]
  · have hh := (hj n).diff (speedDomain_convex _ _ _) (hi _ hu.le) (hi _ hv)
    rw [hu',sub_zero,Real.norm_eq_abs,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
      sub_self,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hvu)] at hh
    exact (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_right (lt_add_one M).le
      (sub_nonneg.mpr hvu)))

end ZeroPlan


end FoldManifolds

