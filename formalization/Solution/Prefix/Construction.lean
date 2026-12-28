module
public import Solution.Prefix.Forward
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Construction on the entire enlarged cylinder at every rank
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l n : ℕ} {b C K e E₀ M : ℝ} {A : ℝ → ℝ} {k : Critical}
  {m : Frame} {d : Bounds} {x : D}

def assemble (p : Data) (n : ℕ) (e : ℝ) (m : Frame) : Frame :=
  let Z := fun x : D => m.start (low p e x.snd)
  let Y := fun x : D => increments p n e x.fst (high p e x.snd) (Z x)
  { m with inc := Y, ψ := fun x => meanPath p e x.fst +
      atObservation x.fst (high p e x.snd) (Z x) (Y x) }

theorem CutDomain.assemble (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ho : OneStep p n e E₀ M) (hm : Starter p n e A k m) :
    Construction p n e A k (FoldManifolds.assemble p n e m) := by
  refine ⟨hm,fun x hx => ?_⟩
  let τ := x.fst
  let v := high p e x.snd
  let Z := m.start (low p e x.snd)
  let Y := increments p n e τ v Z
  have hz := (hm _ (low_mem hx.2 p e) (low_idem _ _ _)).1
  have hy := ho.increments hx.1 hz v
  have ht := observation_mem h.order h.entry he.1 hx.1
  have hs := (ho.columns hx.1 ht hx.2 hz hy).summable h.order
  let z := atObservation τ v Z Y
  change Increments p n e τ v Z Y ∧ fluc n (meanPath p e τ + z - meanPath p e τ) ∧
    HasSum (centered τ v Y) (meanPath p e τ + z - meanPath p e τ - Z τ - pt 0 v) ∧
    ∃ H : Path, Extended p n e τ (last p e) H ∧ H τ = meanPath p e τ + z - meanPath p e τ ∧
      TendstoUniformlyOn (partialPath Z Y) H atTop (Icc τ (last p e))
  rw [add_sub_cancel_left]
  refine ⟨hy,hy.fluc_limit hz ht hs,?_,h.forward_sum he ht hz hy hs⟩
  rw [show z - Z τ - pt 0 v = ∑' j, centered τ v Y j by unfold z atObservation; abel]
  exact hs.hasSum

theorem retained_atBase {w : W} {r : ℝ} (hw : w ∈ ballN n r) (p : Data) :
    P n (atBase p w) = atBase p w := by
  rw [atBase,vOf,P_add,P_flat,← ext_clip,hw.1]

theorem FrozenGraph.entrance (h : FrozenGraph p n d k) {w : W}
    (hw : w ∈ ballN n (2*p.r)) : Elliptic p n (U k (atBase p w)) (atBase p w) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,_,hi⟩ := h
  exact (hu _ (retained_atBase hw p) (hi _ hw).1).2.1

def seed (p : Data) (e : ℝ) (A : ℝ → ℝ) (k : Critical) (w : W) : E :=
  pt (U k (atBase p w) + flat (A (past p e) - ub p)) (ext w)

theorem FrozenGraph.seed (h : FrozenGraph p n d k) {w : W} (hw : w ∈ ballN n (2*p.r))
    (e : ℝ) (A : ℝ → ℝ) : fluc n (FoldManifolds.seed p e A k w) := by
  have h₁ : P n (U k (atBase p w)) = U k (atBase p w) := (h.entrance hw).2.1.1
  refine ⟨⟨?_,?_⟩,ext_zero_apply w⟩
  · simp only [FoldManifolds.seed,pt_fst,P_add,h₁,P_flat]
  · simp only [FoldManifolds.seed,pt_snd,← ext_clip,hw.1]

def initFrame (p : Data) (n : ℕ) (e : ℝ) (A : ℝ → ℝ) (k : Critical) : Frame where
  start w := Classical.epsilon fun Z : Path =>
    Z (past p e) = seed p e A k w ∧ Extended p n e (past p e) (last p e) Z
  inc := 0
  ψ := 0
  τ := 0
  lab := 0
  stop := 0
  inverse := 0
  hit := 0

theorem CutDomain.starter (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hg : FrozenGraph p n d k) (A : ℝ → ℝ) :
    Starter p n e A k (initFrame p n e A k) := by
  intro w hw _
  exact (Classical.epsilon_spec (h.full_interval he (hg.seed hw e A))).symm

theorem CutDomain.construction (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ho : OneStep p n e E₀ M) (hg : FrozenGraph p n d k) (A : ℝ → ℝ) :
    Construction p n e A k (FoldManifolds.assemble p n e (initFrame p n e A k)) :=
  h.assemble he ho (h.starter he hg A)


end FoldManifolds

