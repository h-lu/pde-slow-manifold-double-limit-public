module
public import Solution.Starter.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All the starting estimates of (5.7)–(5.8), including the initial and terminal times
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e t s i K b C M δ : ℝ} {Y Z F G : Path} {x y : E}
  {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {D₀ R E₀ C₀ : ℝ}

variable {S : Family}

theorem RegularStart.jets (hf : RegularStart p n e A k f) (hg : EntranceData p n k)
    (hd : RootDomain p δ) (h : ForceJets p l K b C M) (g : StartGate p l b C δ e R E₀)
    (hr : 2*p.r ≤ 1) (ha : |A (past p e)| ≤ p.d)
    (hw : ‖w‖ < 2*p.r) (ht : t ∈ stepInterval p e) :
    let F := starterMap p n e f
    let T := fderiv ℝ F (par t w)
    ContDiffAt ℝ 1 F (par t w) ∧ ‖T (par 1 0)‖ ≤ E₀*(1 + (J p e:ℝ)^2) ∧
    (1/2 ≤ t → ‖T (par 1 0)‖ ≤ E₀) ∧
    ∀ i ∈ Icc (-p.h) p.h, ∀ z, ‖obs p i (T (par 0 z))‖ ≤ E₀ * ‖lower p i (ext z)‖ := by
  obtain ⟨f',he,hf'⟩ := hf
  obtain ⟨V,hs,hv⟩ := he.surface hg hd h g.parameter g.small
  obtain ⟨hz,hz₀⟩ := hv w hw
  have h₀ := (activeLow_mem n e hw).1
  have h₁ : starterMap p n e f = surfaceChart (past p e) (last p e) (started p n e f') := by
    funext x
    rw [starterMap,hf']
    rfl
  have hi := he.lift hw
  have hk : Compatible p e (started p n e f' w (past p e))
      (evalForce p n e (started p n e f' w) (past p e)) (V w (past p e)) := by
    rw [hz₀,evalForce,hi.2]
    exact seed_compatible hg h₀ (activeLow_mem n e hw).2 A
  have hm := flowCost_pos p l b C e
  dsimp only
  rw [h₁,hs.columns ht hw,chartCol_apply,par_fst,par_snd,one_smul,map_zero,add_zero]
  refine ⟨hs.extended (wider_mem hs.interval ht) hw,?_,?_,?_⟩
  · refine (h.early g.parameter g.small hz ht).trans (le_trans ?_ g.early)
    rw [hz₀]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (hd.speed_bound h.toCutDomain g.parameter g.small hg h₀ hr A) _) hm.le
  · intro ht'
    refine (h.late g.parameter g.small hi.1 hz hk ht ht').trans (le_trans ?_ g.late)
    rw [hi.2]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hd.seed_size hg h₀ ha) _)
      (mul_nonneg zero_le_two hm.le)
  · intro i hi' z
    rw [chartCol_apply,par_fst,par_snd,zero_smul,zero_add]
    exact he.column hg hd h g hw ht hi' z

theorem Starter.galerkin (hf : Starter p n e A k f) (hf' : Starter p m e A k' f')
    (hg : EntranceData p n k) (hg' : EntranceData p m k') (hd : RootDomain p δ)
    (h : CutDomain p l K b C) (g : StartGate p l b C δ e R E₀)
    (hn : 0 < n) (hnm : Subrank n m) (hw : w ∈ ballN n (2*p.r)) (hl : low p e w = w)
    (ht : t ∈ stepInterval p e) (hi : i ∈ Icc (-p.h) p.h) :
    ‖obs p i (f.start w t-f'.start w t)‖ ≤ E₀ * (n:ℝ)^(i-p.h-2) :=
  (h.starter_rank g.parameter hd g.small hi hn hnm hg hg' hf hf' hw hl ht).trans
    (mul_le_mul_of_nonneg_right (g.common h.length ht h) (by positivity))

theorem RegularStart.bounds
    (hf : ∀ n, RegularStart p n e (S.A e) (S.crit n) (S.m e n))
    (hg : ∀ n, EntranceData p n (S.crit n)) (hd : RootDomain p δ)
    (h : ForceJets p l K b C M) (g : StartGate p l b C δ e R E₀)
    (hr : 2*p.r ≤ 1) (ha : |S.A e (past p e)| ≤ p.d) (n : ℕ) :
    StarterBounds p S n e E₀ := by
  intro w hw hl t ht x T
  obtain ⟨hc,he,hu,hv⟩ := (hf n).jets (hg n) hd h g hr ha hw.2 ht
  refine ⟨hc,he,hu,fun i hi => ⟨hv i hi,fun hn => ?_⟩⟩
  dsimp only [x,starterMap,par_snd,par_fst]
  rw [hw.1,hl]
  exact (hf n).starter.galerkin (hf pde).starter (hg n) (hg pde) hd h.toCutDomain g
    hn (.top n) hw hl ht hi


end FoldManifolds
