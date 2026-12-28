module
public import Solution.Rank.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first material variation, including its time component
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {ι : Type} {φ : Filter ι} {p : Data} {e t K b C M H N δ R : ℝ} {l n j : ℕ}
  {r : ι → ℕ} {κ : ℕ → Critical} {v w : ι → W} {z a : W} {k : Critical} {A : ℝ → ℝ}
  {S : Family}

theorem P_limit {U : ι → X} {x : X} (hr : Tendsto r φ atTop) (hu : Tendsto U φ (𝓝 x)) :
    Tendsto (fun i => P (r i) (U i)) φ (𝓝 x) := by
  have hh := rank_restrict hr ((ptFast.continuous.tendsto x).comp hu)
  exact (fastCL.continuous.tendsto _).comp hh

theorem RootDomain.speed_limit (h : RootDomain p δ) (hf : ForceJets p l K b C M)
    (he : e ∈ Ioc 0 p.b) (hg : ∀ n, EntranceData p n (κ n)) (hr : Tendsto r φ atTop)
    (hz : ‖z‖ < 2*p.r) (hw : Tendsto w φ (𝓝 z)) (A : ℝ → ℝ) :
    Tendsto (fun i => seedSpeed p (r i) e A (κ (r i)) (activeLow p (r i) e (w i))) φ
      (𝓝 (seedSpeed p pde e A (κ pde) (activeLow p pde e z))) := by
  have hh := (activeLow_mem pde e hz).1
  have hs : pairLift p pde (κ pde) (activeLow p pde e z) ∈ ball (rootState p) δ := by
    rw [pairLift_apply hh]
    exact h.inside (hg pde) hh
  have h₀ := h.pair_limit hg hr hz hw e
  have h₁ := hf.rank_force he hr (left_mem_Icc.mpr (hf.interval he).le) tendsto_const_nhds
    (h.seed_limit hg hr hz hw e A)
  have hu := P_limit hr ((h.smooth _ hs).continuousAt.tendsto.comp h₀)
  have hv := (((slowFlux p e).continuous.tendsto _).comp (activeLow_limit p e hr hw)).const_smul e
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hp := (T.continuous.tendsto _).comp (hu.prodMk_nhds hv)
  simp only [seedSpeed,baseFlux,P_pde]
  exact h₁.sub hp

theorem PrefixJets.first_value {f : Frame} {F : ℕ → D → Path} {x : D}
    (q : PrefixJets p n e f F) (hf : Starter p n e A k f) (hx : x ∈ wideSet p e) :
    readPrefix p n e f (J p e) x (past p e) = activeSeed p n e A k x.snd := by
  rw [q.wide.start_eq hx le_rfl]
  exact (hf.lift hx.2).2

theorem PrefixJets.first_speed {f : Frame} {F : ℕ → D → Path} {x : D}
    (q : PrefixJets p n e f F) (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (hx : x ∈ wideSet p e) :
    F (J p e) x (past p e) = seedSpeed p n e A k (activeLow p n e x.snd) := by
  have hc := q.compatible hx (J p e) (left_mem_Icc.mpr q.interval.le)
  dsimp only [evalForce] at hc
  rw [q.first_value hf hx] at hc
  obtain ⟨ha,hb⟩ := activeLow_mem n e hx.2
  exact Compatible.unique hc (seed_compatible hg ha hb A)

theorem PrefixJets.first_column {f : Frame} {F : ℕ → D → Path} {x : D}
    (q : PrefixJets p n e f F) (hf : Starter p n e A k f) (hg : EntranceData p n k)
    (hx : x ∈ wideSet p e) (u : D) :
    shiftedColumn p n e f F x u (J p e) (past p e) =
      u.fst • seedSpeed p n e A k (activeLow p n e x.snd) +
        fderiv ℝ (activeSeed p n e A k) x.snd u.snd := by
  have hd := ((activeSeed_smooth hg hx.2 e A).differentiableAt one_ne_zero).hasFDerivAt
  have he : HasFDerivAt (fun z => readPrefix p n e f (J p e) z (past p e))
      (fderiv ℝ (activeSeed p n e A k) x.snd ∘L labelCL) x := by
    refine (hd.comp x labelCL.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [(wide_open _ _).eventually_mem hx] with y hy
    exact q.first_value hf hy
  rw [shiftedColumn,pathColumn,q.first_speed hf hg hx,he.fderiv]
  rfl

end FoldManifolds
