module
public import Solution.Germ.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A slow-coordinate bound for every short-time label derivative in a germ
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → E} {A : V →L[ℝ] E} {L : X →L[ℝ] E} {k : Critical}
  {e t K R D₀ : ℝ} {x y : E} {M : Set E} {S : Family} {w z : W}

theorem derivative_slow {F : W → E} {B : W →L[ℝ] E}
    (hd : HasFDerivAt F B w)
    (h : ∀ᶠ v in 𝓝 w, ‖F v-F w‖ ≤ K*‖(F v-F w).snd‖) (z : W) :
    ‖B z‖ ≤ K*‖(B z).snd‖ := by
  have hc : HasDerivAt (fun t : ℝ => w+t • z) z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add w
  have ht := ((show HasFDerivAt F B (w+(0:ℝ) • z) by simpa using hd).comp_hasDerivAt
    0 hc).tendsto_slope_zero_right
  refine le_of_tendsto_of_tendsto ht.norm ((slowCL.continuous.continuousAt.tendsto.comp ht).norm.const_mul K) ?_
  have h₀ : Tendsto (fun t : ℝ => w+t • z) (𝓝[>] 0) (𝓝 w) :=
    (show Tendsto (fun t : ℝ => w+t • z) (𝓝 0) (𝓝 w) by
      simpa only [zero_smul,add_zero] using hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  filter_upwards [h₀.eventually h] with t hh
  simp only [zero_add,zero_smul,add_zero,Function.comp_apply,map_smul,norm_smul]
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

theorem SlowGraph.slice (h : SlowGraph M x)
    {F : ℝ → W → E} {a : ℝ} (ha : 0 < a)
    (hs : ∀ t ∈ Icc 0 a, ∀ᶠ v in 𝓝 (0:W), F t v ∈ M)
    (hc : Tendsto (fun t => F t 0) (𝓝[>] (0:ℝ)) (𝓝 x))
    (hd : ∀ t ∈ Icc 0 a, ∀ᶠ v in 𝓝 (0:W), DifferentiableAt ℝ (F t) v) :
    ∃ K > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝 (0:W), ∀ z,
      ‖fderiv ℝ (F t) v z‖ ≤ K*‖(fderiv ℝ (F t) v z).snd‖ := by
  obtain ⟨K,hK,O,hO,hh⟩ := h
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp hO
  refine ⟨K,hK,?_⟩
  filter_upwards [hc.eventually (ho.mem_nhds hx),Ioc_mem_nhdsGT ha] with t ht ha'
  have ha'' := Ioc_subset_Icc_self ha'
  have hi := hd t ha''
  have hj : ∀ᶠ v in 𝓝 (0:W), F t v ∈ M ∩ O :=
    (hs t ha'').and (hi.self_of_nhds.continuousAt.eventually
      (mem_of_superset (ho.mem_nhds ht) hu))
  filter_upwards [hi,eventually_eventually_nhds.mpr hj] with v hv he z
  exact derivative_slow hv.hasFDerivAt (he.mono fun _ hw => hh _ hw _ he.self_of_nhds) z


theorem raw_label {n : ℕ} {p : Data} (k : Critical) (ht : t ∈ launchSpan p e 0) :
    (fun v => rawPath (uncorrected p n e k) v t) =
      (fun v => bare p n e 0 (ai p e) k v t + meanPath p e t) :=
  funext fun v => raw_eq n k v ht

theorem raw_label_diff {n : ℕ} {p : Data} {m : ℕ} {b C H : ℝ}
    (d : LaunchTime p e 0) (h : ForceJets p m K b C H)
    (hg : EntranceData p n k) (hw : ‖w‖ < 2*p.r) (ht : t ∈ launchSpan p e 0) :
    HasFDerivAt (fun v => rawPath (uncorrected p n e k) v t)
      (labelDiff (bare p n e 0 (ai p e) k) t w) w := by
  rw [raw_label k ht]
  exact (d.labels h hg (ai p e) hw ht).hasFDerivAt.add_const _

def RawColumnsTurn (p : Data) (k : Critical) (e : ℝ) :=
  ∀ K > 0, ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ᶠ v in 𝓝 (0:W), ∃ z : W,
    let y := labelDiff (bare p pde e 0 (ai p e) k) t v z
    K*‖y.snd‖ < ‖y‖

variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {R₀ δ M₀ : ℝ}
theorem RawStage.no_local (h : RawStage j₀ R₀ δ M₀ e)
    (ht : RawColumnsTurn p (q.κ pde) e) {S : Family} (hc : S.crit = q.κ)
    (hr : S.raw = freeRaw q) : NoLocalTube {p with r := R₀} S e := by
  let P := {p with r := R₀}
  unfold NoLocalTube
  rw [hr,hc]
  dsimp only
  rintro ⟨N,hN,r,hr',u,hu,hi⟩
  have h₀ := zero_mem_ballN pde h.radius.1
  have hp := h.big h₀
  have hh := hN.slow_graph ((h.data pde).smooth _ hp)
  let F := fun t w => rawPath (freeRaw q e pde) w t
  have hs (t : ℝ) (ht : t ∈ Icc 0 u) : ∀ᶠ w in 𝓝 (0:W), F t w ∈ N := by
    filter_upwards [Metric.ball_mem_nhds (0:W) hr'.1] with w hw
    exact (hi w ⟨clip_pde w,mem_ball_zero_iff.mp hw⟩).2 ht
  have hy := h.extend hp.2 pde
  have hi' : 0 < horizon p e := (testEnd_mem q.domain.entry h.rate).1.trans
    (testEnd_mem q.domain.entry h.rate).2
  have hu' := (hi _ (zero_mem_ballN _ hr'.1)).1.trans (h.fixed h₀).time.2
  have hv : Tendsto (fun t => F t 0) (𝓝[>] (0:ℝ)) (𝓝 (translated P (q.κ pde) e 0)) := by
    have hx := hy.full_cont 0 (left_mem_Icc.mpr hi'.le)
    rw [show translated P (q.κ pde) e 0 = rawPath (freeRaw q e pde) 0 0 from (h.starts hp).symm]
    exact hx.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hi'))
  have hd (t : ℝ) (ht : t ∈ Icc 0 u) : ∀ᶠ v in 𝓝 (0:W), HasFDerivAt (F t)
      (labelDiff (bare p pde e 0 (ai p e) (q.κ pde)) t v) v := by
    filter_upwards [Metric.ball_mem_nhds (0:W) (by linarith [h.radius.1] : 0 < 2*R₀)]
      with v hv
    exact raw_label_diff (p := P) h.stamp (q.domain.withRadius R₀) (h.data pde) (mem_ball_zero_iff.mp hv)
      (h.last_bound (Icc_subset_Icc_right hu'.le ht))
  obtain ⟨K,hK,hg⟩ := hh.slice (F := F) hu hs hv
    (fun t ht => (hd t ht).mono fun _ hx => hx.differentiableAt)
  obtain ⟨t,hf,hg,h₁⟩ := ((ht _ hK).and_eventually (hg.and (Ioc_mem_nhdsGT hu))).exists
  obtain ⟨v,⟨z,hz⟩,ha,hb⟩ := (hf.and_eventually (hg.and (hd _ (Ioc_subset_Icc_self h₁)))).exists
  have hl := ha z
  rw [hb.fderiv] at hl
  exact hz.not_ge hl


end FoldManifolds
