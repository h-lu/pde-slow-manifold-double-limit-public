module
public import Solution.WeakInput.Zero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact low labels at matched physical entrances for a heat equation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {k₀ z z' : ℕ} {G₀ : ℕ → Path} {U V₀ D₀ C₀ c a₀ : ℝ}
  {f' : Frame} {ν : ℕ → ℝ} {x₀ f₀ : ℝ → X} {y₀ : X}
variable {v₀ v₁ : W} {Y₁ Y₂ : E} {D₁ D₂ D₃ D₄ : ℝ}
variable {v₂ : W} {K₀ : ℝ} {k' : Critical}

theorem Construction.zero_entrance (hc : Construction p n e A k f) (g : CutDomain p l K b C)
    (he : 0 < e) (hg : p.R.g = 0) (hE : 0 ≤ E₀) (hs : OneStep p n e E₀ c)
    (hw : w ∈ ballN n (2*p.r)) (hj : j+1 < J p e) :
    entrySlow f w (j+1) = Real.exp (-(e*μ p (j+1)*(0-past p e)))*w j := by
  have ht : (0:ℝ) ∈ Icc 0 (horizon p e) :=
    ⟨le_rfl,by have := g.entry; unfold horizon; positivity⟩
  have hp := hc.2 (par 0 w) ⟨ht,hw⟩
  obtain ⟨hz,hinit⟩ := hc.1 _ (low_mem hw _ _) (low_idem _ _ _)
  have ha : IncrementData p n e E₀ c (high p e w) (f.start (low p e w)) (f.inc (par 0 w)) :=
    ⟨hs,hz,hp.increments,ht,hE⟩
  have h₀ := observation_mem g.order g.entry he ht
  have hv := ((slowRow (j+1)).continuous.tendsto _).comp
    (partialPath_tendsto hp.centered.summable (f.start (low p e w)))
  have hu : (slowRow (j+1)) (f.ψ (par 0 w)-meanPath p e 0) =
      (partialPath (f.start (low p e w)) (f.inc (par 0 w)) (J p e) 0).snd (j+1) := by
    rw [show meanPath p e 0 = meanPath p e (par 0 w).fst from rfl,hp.sum]
    refine tendsto_nhds_unique hv (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (J p e)] with r hr using
      (ha.zero_prefix g he hg hj hr).symm
  have hsum : ∑ j ∈ Finset.range (J p e), f.inc (par 0 w) j = 0 := by
    apply Finset.sum_eq_zero
    intro a h
    have hi := hp.increments a
    rwa [ite_eq_right (fun h' => (Finset.mem_range.mp h).not_ge h'.1)] at hi
  change (f.ψ (par 0 w)-meanPath p e 0).snd (j+1) = _ at hu
  rw [partialPath,hsum,add_zero,hz.zero_slow hg _
    (left_mem_Icc.mpr (h₀.1.trans h₀.2)) h₀,hinit] at hu
  simpa [entrySlow,lp.coeFn_sub,meanPath,low,clip_apply,show keeps (J p e) (j+1) from Or.inr hj]
    using hu

theorem InputPair.exact_labels (h : InputPair p l n K b C e E₀ c i S w v₀ v₁)
    (hg : p.R.g = 0) (hn : J p e ≤ n) : low p e v₀ = low p e v₁ := by
  refine eq_of_coords fun j => ?_
  rw [low,clip_apply,clip_apply]
  split
  · next hj =>
      have hj' := hj.resolve_left (J_pos p e).ne'
      have h₀ := (h.laws n).1.zero_entrance h.domain h.ep.1 hg h.cost (h.laws n).2
        (h.initial.wide h.radius) hj'
      have h₁ := (h.laws pde).1.zero_entrance h.domain h.ep.1 hg h.cost (h.laws pde).2
        (h.limit.wide h.radius) hj'
      rw [h.initial.slow] at h₀
      rw [h.limit.slow,clip_pde] at h₁
      have hk : keeps n (j+1) := Or.inr (hj'.trans_le hn)
      have heq : atBase p (clip n w) (j+1) = atBase p w (j+1) := by
        simp [atBase,vOf,clip_apply,hk]
      exact mul_left_cancel₀ (Real.exp_pos _).ne' (h₀.symm.trans (heq.trans h₁))
  · rfl

end FoldManifolds
