module
public import Solution.Fold.Margins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The single vertical zero over every mean and every sufficiently small fluctuation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K : ℝ}
namespace FrozenPlan

variable (d : FrozenPlan p K) {n : ℕ} {x : D} {a v : ℝ} {z : W} {w : X}

variable {m M U : ℝ}

theorem velocity_close (h : JetBounds (speedDomain d.A d.V d.Z) 3 M (d.velocity n))
    (ha : |a| ≤ d.A) (hz : ‖z‖ < d.Z) (hv : |v| ≤ d.V) :
    |d.velocity n (par a z,v) - p.R.f (a,v,0)| ≤ M*‖z‖ ∧
    |verticalD (d.velocity n) (par a z,v) - fv p.R (a,v,0)| ≤ M*‖z‖ := by
  have h₀ : (par a 0,v) ∈ speedDomain d.A d.V d.Z := ⟨ha,by simpa using d.zpos,hv⟩
  have h₁ : (par a z,v) ∈ speedDomain d.A d.V d.Z := ⟨ha,hz,hv⟩
  have hc := speedDomain_convex d.A d.V d.Z
  have hh := h.diff hc h₀ h₁
  have hd := h.derivative.diff hc h₀ h₁
  have he : ‖(par a z,v) - (par a 0,v)‖ = ‖z‖ := by
    simp [Prod.norm_def,par_sub]
  rw [he,Real.norm_eq_abs,d.velocity_flat n ha hv] at hh
  rw [he] at hd
  have ht := ContinuousLinearMap.le_of_opNorm_le _ hd ((0:D),(1:ℝ))
  rw [Real.norm_eq_abs,sub_apply,d.velocity_diff_flat n ha hv] at ht
  refine ⟨hh,?_⟩
  simpa [verticalD,Prod.norm_def] using ht

theorem single_root (h : JetBounds (speedDomain d.A d.V d.Z) 3 M (d.velocity n))
    (ha : |a| ≤ d.A) (hz : ‖z‖ < d.Z) (hM : M*‖z‖ < m/2)
    (hm : 0 < m) (h₁ : m ≤ p.R.f (a,-d.V,0)) (h₂ : p.R.f (a,d.V,0) ≤ -m)
    (h₃ : ∀ v ∈ Icc (-d.V) d.V, m ≤ max |p.R.f (a,v,0)| (-fv p.R (a,v,0))) :
    ∃ t, |t| < d.V ∧ d.velocity n (par a z,t) = 0 ∧
      (∀ v, |v| ≤ d.V → (d.velocity n (par a z,v) = 0 ↔ v = t)) ∧
      verticalD (d.velocity n) (par a z,t) ≤ -(m/2) := by
  let f := fun s => d.velocity n (par a z,s)
  let g := fun s => verticalD (d.velocity n) (par a z,s)
  have hd (s) (hs : s ∈ Icc (-d.V) d.V) : HasDerivAt f (g s) s :=
    (h.hasFDerivAt (show (par a z,s) ∈ speedDomain d.A d.V d.Z from
      ⟨ha,hz,abs_le.mpr hs⟩)).comp_hasDerivAt s (f := fun t => (par a z,t))
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have hn (s) (hs : s ∈ Icc (-d.V) d.V) (he : f s = 0) : g s ≤ -(m/2) := by
    obtain ⟨hc,hl⟩ := d.velocity_close h ha hz (abs_le.mpr hs)
    change d.velocity n (par a z,s) = 0 at he
    rw [he,zero_sub,abs_neg] at hc
    have hu := (le_max_iff.mp (h₃ s hs)).resolve_left (by linarith)
    unfold g
    linarith [(abs_le.mp hl).2]
  have h₄ := (d.velocity_close h ha hz (show |-d.V| ≤ d.V by simp [abs_of_pos d.vpos])).1
  have h₅ := (d.velocity_close h ha hz (show |d.V| ≤ d.V by simp [abs_of_pos d.vpos])).1
  obtain ⟨t,ht,hf,hu⟩ := negative_zero_exists (f := f) (neg_lt_self d.vpos)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs he => ⟨g s,by linarith [hn s hs he],hd s hs⟩)
    (by unfold f; linarith [(abs_le.mp h₄).1]) (by unfold f; linarith [(abs_le.mp h₅).2])
  exact ⟨t,abs_lt.mpr ht,hf,fun v hv => hu v (abs_le.mp hv),
    hn _ (Ioo_subset_Icc_self ht) hf⟩

def B (n : ℕ) (x : D) := Classical.epsilon fun v => |v| < d.V ∧ d.velocity n (x,v) = 0

theorem vertical_zero :
    ∃ U ∈ Ioc 0 d.Z, ∃ m > 0, ∀ n,
      ImplicitZero (meanDomain d.A U) d.V m (d.velocity n) (d.B n) := by
  obtain ⟨M,hm,hM⟩ := d.velocity_jets
  obtain ⟨m,hp,hh⟩ := d.root_margin
  have he : ∀ᶠ U in 𝓝 (0:ℝ), M*U < m/2 :=
    (continuous_const.mul continuous_id' : Continuous (fun s => M*s)).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hp))
  obtain ⟨U,hU,h₀⟩ := ((he.and (gt_mem_nhds d.zpos)).filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)).exists
  have h₁ : U < d.Z := hU.2
  refine ⟨U,⟨h₀,h₁.le⟩,m/2,half_pos hp,fun n => ?_⟩
  have hs (x) (hx : x ∈ meanDomain d.A U) :
      |d.B n x| < d.V ∧ d.velocity n (x,d.B n x) = 0 ∧
      (∀ v, |v| < d.V → d.velocity n (x,v) = 0 → d.B n x = v) ∧
      verticalD (d.velocity n) (x,d.B n x) ≤ -(m/2) := by
    obtain ⟨ht,hb,hv⟩ := hh _ (abs_le.mp hx.1.le)
    obtain ⟨t,ht₁,ht₂,hu,hg⟩ := d.single_root (hM n) hx.1.le (hx.2.trans h₁)
      ((mul_le_mul_of_nonneg_left hx.2.le hm).trans_lt hU.1) hp ht hb hv
    have hx' : par x.fst x.snd = x := rfl
    rw [hx'] at ht₂ hu hg
    have hB : |d.B n x| < d.V ∧ d.velocity n (x,d.B n x) = 0 :=
      Classical.epsilon_spec (show ∃ v, |v| < d.V ∧ d.velocity n (x,v) = 0 from ⟨t,ht₁,ht₂⟩)
    rw [(hu _ hB.1.le).mp hB.2]
    exact ⟨ht₁,ht₂,fun v hv he => ((hu v hv.le).mp he).symm,hg⟩
  exact ⟨half_pos hp,fun _ hx => (hs _ hx).1,fun _ hx => (hs _ hx).2.1,
    fun _ hx => (hs _ hx).2.2.1,fun _ hx => (hs _ hx).2.2.2⟩

end FrozenPlan

end FoldManifolds

