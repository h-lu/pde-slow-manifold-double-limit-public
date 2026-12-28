module
public import Solution.Rank.Edges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passing to the infinite rank in a fixed prefix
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
variable {f : Frame} {F : ℕ → D → Path} {x y : D} {u X₀ : ι → D} {T : ℕ → ℕ → D → Path}
variable {D₀ : ℝ}

structure RankJets (p : Data) (l : ℕ) (K b C M e H N δ R : ℝ)
    (S : Family) (T : ℕ → ℕ → D → Path) : Prop where
  force : ForceJets p l K b C M
  stable : RootStability p δ R
  chain : ChainGate p l b C M e H N (2*p.r)
  entrance : ∀ n, EntranceData p n (S.crit n)
  seed : ∀ n, Starter p n e (S.A e) (S.crit n) (S.m e n)
  jets : ∀ n, PrefixJets p n e (S.m e n) (T n)

def rankPrefix (p : Data) (S : Family) (e : ℝ) (j n : ℕ) :=
  readPrefix p n e (S.m e n) j

def rankColumn (p : Data) (S : Family) (e : ℝ) (T : ℕ → ℕ → D → Path)
    (j n : ℕ) (x u : D) := shiftedColumn p n e (S.m e n) (T n) x u j

namespace RankJets
variable (q : RankJets p l K b C M e H N δ R S T)
  (hr : Tendsto r φ atTop) (hx : x ∈ wideSet p e) (hz : Tendsto X₀ φ (𝓝 x))
include q hr hx hz

theorem values (hj : J p e ≤ j) :
    PathLimit p e φ (fun i => rankPrefix p S e j (r i) (X₀ i))
      (rankPrefix p S e j pde x) := by
  have hm := hz.eventually ((wide_open _ _).eventually_mem hx)
  have he := q.chain.parameter
  have hh (k : ℕ) : ∀ᶠ i in φ,
      Extended p (r i) e (past p e) (last p e) (rankPrefix p S e k (r i) (X₀ i)) :=
    hm.mono fun i hi => (q.jets (r i)).wide.extended hi k
  induction j,hj using Nat.le_induction with
  | base =>
    refine q.force.forward_limit_rank he hr ((q.jets pde).wide.extended hx _) (hh _) ?_
    rw [rankPrefix,(q.jets pde).first_value (q.seed _) hx]
    refine (q.stable.seed_limit q.entrance hr hx.2
      ((labelCL.continuous.tendsto _).comp hz) e (S.A e)).congr' ?_
    filter_upwards [hm] with i hi
    exact ((q.jets (r i)).first_value (q.seed _) hi).symm
  | succ j hj ih =>
    have hp : J p e ≤ j ∧ keeps pde j := ⟨hj,Or.inl rfl⟩
    have h₁ : ∀ᶠ i in φ, J p e ≤ j ∧ keeps (r i) j :=
      (hr.eventually (eventually_gt_atTop j)).mono fun _ hi => ⟨hj,Or.inr hi⟩
    refine q.force.solution_step_limit he (q.chain.column j hj) hr
      (τ := x.fst) (s := fun i => (X₀ i).fst) (hm.mono fun _ hi => wide_step hi)
      ((timeCL.continuous.tendsto _).comp hz) (wide_step hx)
      (hh j) (hh (j+1)) ((q.jets pde).wide.extended hx j)
      ((q.jets pde).wide.extended hx (j+1)) ih
      ((hm.and h₁).mono fun i hi => (q.jets (r i)).step_edges hi.1 hi.2)
      ((q.jets pde).step_edges hx hp) ?_
    have ha := (q.jets pde).step_row hx hp
    simp only [rankPrefix,ha]
    refine (activeHigh_limit p e hr hz hj).congr' ?_
    exact (hm.and h₁).mono fun i hi => ((q.jets (r i)).step_row hi.1 hi.2).symm

theorem initial_column (hu : Tendsto u φ (𝓝 y)) :
    Tendsto (fun i => rankColumn p S e T (J p e) (r i) (X₀ i) (u i) (past p e))
      φ (𝓝 (rankColumn p S e T (J p e) pde x y (past p e))) := by
  have he := q.chain.parameter
  have ht := (timeCL.continuous.tendsto _).comp hu
  have hw := (labelCL.continuous.tendsto _).comp hz
  have hv := (labelCL.continuous.tendsto _).comp hu
  have h₁ := q.stable.speed_limit q.force he q.entrance hr hx.2 hw (S.A e)
  have h₂ := q.stable.seed_variation_limit q.entrance hr hx.2 hw hv e (S.A e)
  rw [rankColumn,(q.jets pde).first_column (q.seed _) (q.entrance _) hx]
  refine ((ht.smul h₁).add h₂).congr' ?_
  filter_upwards [hz.eventually ((wide_open _ _).eventually_mem hx)] with i hi
  exact ((q.jets (r i)).first_column (q.seed _) (q.entrance _) hi (u i)).symm

theorem columns (hu : Tendsto u φ (𝓝 y)) (hj : J p e ≤ j) :
    PathLimit p e φ (fun i => rankColumn p S e T j (r i) (X₀ i) (u i))
      (rankColumn p S e T j pde x y) := by
  have hm := hz.eventually ((wide_open _ _).eventually_mem hx)
  have he := q.chain.parameter
  have hd : Tendsto (fun i => (u i).fst) φ (𝓝 y.fst) := (timeCL.continuous.tendsto _).comp hu
  have hh (k : ℕ) : ∀ᶠ i in φ, VarPath p (r i) e (rankPrefix p S e k (r i) (X₀ i))
      (u i).fst (rankColumn p S e T k (r i) (X₀ i) (u i)) :=
    hm.mono fun i hi => (q.jets (r i)).variation hi k _
  induction j,hj using Nat.le_induction with
  | base =>
    exact q.force.variation_limit_rank he hr (q.values hr hx hz le_rfl)
      ((q.jets pde).variation hx _ _) (hh _) (q.initial_column hr hx hz hu) hd
  | succ j hj ih =>
    have hp : J p e ≤ j ∧ keeps pde j := ⟨hj,Or.inl rfl⟩
    have h₁ : ∀ᶠ i in φ, J p e ≤ j ∧ keeps (r i) j :=
      (hr.eventually (eventually_gt_atTop j)).mono fun _ hi => ⟨hj,Or.inr hi⟩
    have h₂ := q.values hr hx hz hj
    have h₃ := q.values hr hx hz (Nat.le_succ_of_le hj)
    have hb := ((h₃.force q.force he hr).sub (h₂.force q.force he hr)).scale hd
    refine q.force.variation_step_limit he (q.chain.column j hj) hr
      (τ := x.fst) (s := fun i => (X₀ i).fst) (hm.mono fun _ hi => wide_step hi)
      ((timeCL.continuous.tendsto _).comp hz) (wide_step hx)
      h₂ h₃ hd (hh j) (hh (j+1))
      ((q.jets pde).variation hx j y) ((q.jets pde).variation hx (j+1) y) ih
      ?_ ((q.jets pde).material_boundary hx hp y) ?_ hb ?_
    · exact (hm.and h₁).mono fun i hi => (q.jets (r i)).material_boundary hi.1 hi.2 (u i)
    · exact continuousOn_const.smul
        (((q.jets pde).wide.extended hx (j+1)).evolution.2.2.1.sub
          ((q.jets pde).wide.extended hx j).evolution.2.2.1)
    · have ha := (q.jets pde).material_row hx hp y
      simp only [rankColumn,ha]
      refine (activeHigh_limit p e hr hu hj).congr' ?_
      exact (hm.and h₁).mono fun i hi => ((q.jets (r i)).material_row hi.1 hi.2 (u i)).symm

end RankJets

end FoldManifolds
