module
public import Solution.Prefix.Comparison
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar uniqueness back to the negative preparation time
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l u e C t₀ : ℝ} {A B : ℝ → ℝ} {n : ℕ} {m : Frame} {k : Critical}

def ScalarOrbit (p : Data) (e l u : ℝ) (A : ℝ → ℝ) :=
  ∀ t ∈ Icc l u, HasDerivAt A (p.R.f (A t,clock p e t,e)) t

theorem ScalarOrbit.continuous (h : ScalarOrbit p e l u A) : ContinuousOn A (Icc l u) :=
  fun t ht => (h t ht).continuousAt.continuousWithinAt

theorem ScalarOrbit.backward (h : ScalarOrbit p e l u A) (h' : ScalarOrbit p e l u B)
    (hs : ∀ t ∈ Icc l u, ContDiffAt ℝ ∞ p.R.f (A t,clock p e t,e))
    (hu : A u = B u) : EqOn A B (Icc l u) := by
  let s := {t | A t = B t}
  have hc : IsClosed (s ∩ Icc l u) := by
    rw [inter_comm]
    simpa only [preimage,mem_singleton_iff,Pi.sub_apply,sub_eq_zero,s] using
      (h.continuous.sub h'.continuous).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0:ℝ)))
  refine fun _ ht => hc.Icc_subset_of_forall_exists_lt hu ?_ ht
  intro t ht y hy
  have ht' := Ioc_subset_Icc_self ht.2
  have heq : A t = B t := ht.1
  obtain ⟨K,U,hU,hL⟩ := ((hs t ht').of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  let R := fun s (a : ℝ) => (a,clock p e s,e)
  have hm (f : ℝ → ℝ) (hf : ContinuousAt f t) (h₀ : A t = f t) :
      ∀ᶠ s in 𝓝 t, R s (f s) ∈ U := by
    have hr : ContinuousAt (fun s => R s (f s)) t :=
      hf.prodMk ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id' _))).prodMk
        continuousAt_const)
    exact hr.preimage_mem_nhds (by change U ∈ 𝓝 (f t,clock p e t,e); rwa [← h₀])
  obtain ⟨a,b,hab,hm'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hm A (h _ ht').continuousAt rfl).and (hm B (h' _ ht').continuousAt heq))
  obtain ⟨d,hd,hdt⟩ := exists_between (max_lt (max_lt ht.2.1 (show y < t from hy)) hab.1)
  obtain ⟨⟨hld,hyd⟩,had⟩ := (max_lt_iff.mp hd).imp_left max_lt_iff.mp
  have hI := Icc_subset_Icc hld.le ht.2.2
  have hr : Ioc d t ⊆ Ioo a b := Ioc_subset_Ioo_right hab.2 |>.trans (Ioo_subset_Ioo_left had.le)
  let G := fun v => {z | R v z ∈ U}
  have hl (v : ℝ) (_ : v ∈ Ioc d t) :
      LipschitzOnWith K (fun z => p.R.f (R v z)) (G v) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz z' hz'
    simpa only [R,Prod.dist_eq,dist_self,max_self,max_eq_left dist_nonneg] using
      hL.dist_le_mul (R v z) hz (R v z') hz'
  have hf := ODE_solution_unique_of_mem_Icc_left
    (v := fun v z => p.R.f (R v z)) hl (h.continuous.mono hI)
    (fun _ hv => (h _ (hI (Ioc_subset_Icc_self hv))).hasDerivWithinAt)
    (fun _ hv => (hm' (hr hv)).1) (h'.continuous.mono hI)
    (fun _ hv => (h' _ (hI (Ioc_subset_Icc_self hv))).hasDerivWithinAt)
    (fun _ hv => (hm' (hr hv)).2) heq
  exact ⟨d,hf (left_mem_Icc.mpr hdt.le),hyd.le,hdt⟩

theorem Homogeneous.backward (h : Homogeneous p e C (past p e) t₀ A)
    (hs : ∀ t ∈ Icc (past p e) 0, ContDiffAt ℝ ∞ p.R.f (A t,clock p e t,e))
    (hb : entryRoot p e (B 0)) (h' : ScalarOrbit p e (past p e) 0 B) :
    EqOn A B (Icc (past p e) 0) := by
  obtain ⟨hr,_,ha,_,ht,_,hh⟩ := h
  have hA : ScalarOrbit p e (past p e) 0 A :=
    fun t hv => (hh t (Icc_subset_Icc_right ht.le hv)).1
  exact hA.backward h' hs (ha.trans (hr.unique (Classical.epsilon_spec hr.exists) hb))

theorem Construction.change_orbit (h : Construction p n e A k m)
    (ha : A (past p e) = B (past p e)) : Construction p n e B k m :=
  ⟨fun c hc hl => by rw [← ha]; exact h.1 c hc hl,h.2⟩


end FoldManifolds
