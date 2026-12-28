module
public import Solution.Tangent.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimensions of the unaugmented differential
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {n : ℕ} {x : D} {f : Chart}

def pad (n : ℕ) (z : Fin n → ℝ) : X :=
  pack fun j => if hj : j < n then z ⟨j,hj⟩ else 0

theorem pad_apply (z : Fin n → ℝ) (j : ℕ) :
    pad n z j = if hj : j < n then z ⟨j,hj⟩ else 0 :=
  pack_apply (pack_finite (s := Finset.range n) fun k hk => by
    simp only [Finset.mem_range] at hk
    rw [dite_eq_right hk]) j

def padLinear (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] X where
  toFun := pad n
  map_add' x y := eq_of_coords fun k => by by_cases hk : k < n <;> simp [pad_apply,hk]
  map_smul' a x := eq_of_coords fun k => by by_cases hk : k < n <;> simp [pad_apply,hk]

def finiteDirection (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] D :=
  (parTime.toLinearMap.comp (coeffCL 0).toLinearMap +
    parLabel.toLinearMap.comp tailCL.toLinearMap).comp (padLinear n)

theorem finite_direction_eq (z : Fin n → ℝ) :
    finiteDirection n z = par (pad n z 0) (tail (pad n z)) := by
  change par (pad n z 0) 0 + par 0 (tail (pad n z)) = _
  rw [par_add, add_zero, zero_add]

theorem finite_direction_injective (n : ℕ) : Function.Injective (finiteDirection n) := by
  intro z w h
  rw [finite_direction_eq,finite_direction_eq] at h
  have he := congrArg (fun d : D => vOf d.fst d.snd) h
  simp only [par_fst,par_snd,vOf_decompose] at he
  ext i
  have hi := congrArg (fun v : X => v i.val) he
  simpa [pad_apply,i.isLt] using hi

theorem finite_direction_fixed (z : Fin n → ℝ) :
    clip n (finiteDirection n z).snd = (finiteDirection n z).snd := by
  apply eq_of_coords
  intro k
  rw [clip_apply,finite_direction_eq,par_snd,tail_apply,pad_apply]
  by_cases hk : k+1 < n <;> simp [keeps,hk]

theorem active_finite (hn : 0 < n) (x : D) :
    ∃ z, finiteDirection n z = activeCL n x := by
  refine ⟨fun i => vOf x.fst x.snd i,?_⟩
  rw [finite_direction_eq,active_apply]
  apply par_ext
  · simp [pad_apply,hn]
  · apply eq_of_coords
    intro j
    simp [pad_apply,clip_apply,keeps,pde,hn.ne',vOf]

theorem active_range_finite (hn : 0 < n) :
    FiniteDimensional ℝ (LinearMap.range (activeCL n).toLinearMap) := by
  have le : LinearMap.range (activeCL n).toLinearMap ≤ LinearMap.range (finiteDirection n) := by
    rintro _ ⟨x,rfl⟩
    exact active_finite hn x
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

theorem D_infinite : ¬FiniteDimensional ℝ D := by
  intro h
  let n := Module.finrank ℝ D
  have he := LinearMap.finrank_le_finrank_of_injective (finite_direction_injective (n+1))
  rw [Module.finrank_pi,Fintype.card_fin] at he
  exact Nat.not_succ_le_self n he

theorem lift_injective_active (h : DifferentiableAt ℝ (lift n f) x)
    (hs : Split (fderiv ℝ (lift n f) x)) {v w : D}
    (hv : clip n v.snd = v.snd) (hw : clip n w.snd = w.snd)
    (he : fderiv ℝ (base n f) x v = fderiv ℝ (base n f) x w) : v = w := by
  apply hs.2.2.1
  simp only [lift_deriv (base_diff_of_lift h), add_apply,inactive_apply,hv,hw,sub_self,he]

theorem fullRank_of_lift (h : DifferentiableAt ℝ (lift n f) x)
    (hs : Split (fderiv ℝ (lift n f) x)) (hx : clip n x.snd = x.snd) :
    FullRank n (fderiv ℝ (base n f) x) := by
  let A := fderiv ℝ (base n f) x
  have hi : ∀ v : D, clip n v.snd = v.snd → A v = 0 → v = 0 :=
    fun v hv he => lift_injective_active h hs hv (clip_zero n) (he.trans (map_zero A).symm)
  by_cases hn : n = pde
  · subst n
    have he : lift pde f = base pde f := by
      funext y
      simp [lift,show pt 0 0 = (0:E) from rfl]
    rw [he] at hs
    refine ⟨hs.2.2.2,hi,?_⟩
    rw [ite_eq_left rfl]
    intro hfd
    exact D_infinite (FiniteDimensional.of_injective A.toLinearMap.rangeRestrict
      fun _ _ he => hs.2.2.1 (congrArg Subtype.val he))
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    let B := A.toLinearMap.comp (finiteDirection n)
    have hiB : Function.Injective B := fun v w he => finite_direction_injective n
      (lift_injective_active h hs (finite_direction_fixed v) (finite_direction_fixed w) he)
    have he : LinearMap.range A.toLinearMap = LinearMap.range B := by
      ext y
      constructor
      · rintro ⟨v,rfl⟩
        obtain ⟨z,hz⟩ := active_finite hp v
        exact ⟨z,show A (finiteDirection n z) = A v by
          rw [hz]; exact base_deriv_active (base_diff_of_lift h) hx v⟩
      · rintro ⟨z,rfl⟩
        exact ⟨finiteDirection n z,rfl⟩
    change (LinearMap.range A.toLinearMap).ClosedComplemented ∧ _ ∧ _
    refine ⟨?_,hi,?_⟩
    · rw [he]
      exact ⟨B.range.orthogonalProjectionOnto,fun v =>
        B.range.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
    · rw [ite_eq_right hn]
      change FiniteDimensional ℝ A.toLinearMap.range ∧ Module.finrank ℝ A.toLinearMap.range = n
      rw [he,LinearMap.finrank_range_of_inj hiB, Module.finrank_pi,Fintype.card_fin]
      exact ⟨inferInstance,rfl⟩


theorem lift_active (f : Chart) (hx : clip n x.snd = x.snd) : lift n f x = f x := by
  simp only [lift,base,hx,sub_self,ext_zero,show pt 0 0 = (0:E) from rfl,add_zero]
  rfl

theorem BiLip.embedding {K : ℝ} {V : Set D} (h : BiLip K f V) (hk : 0 ≤ K) :
    IsEmbedding (V.domRestrict f) := by
  have ha : AntilipschitzWith ⟨K,hk⟩ (V.domRestrict f) := by
    refine antilipschitzWith_iff_le_mul_dist.mpr ?_
    intro x y
    rw [Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    exact (h _ x.2 _ y.2).1
  have hb : LipschitzWith ⟨K,hk⟩ (V.domRestrict f) := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro x y
    rw [Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    exact (h _ x.2 _ y.2).2
  exact ha.isEmbedding hb.continuous

theorem Controlled.embedded {K : ℝ} {U₀ V : Set D} (h : Controlled K (lift n f) V)
    (hk : 0 ≤ K) (hu : U₀ ⊆ V) (ha : ∀ x ∈ U₀, clip n x.snd = x.snd)
    (hr : ∀ x ∈ U₀, retained n (f x)) : Embedded n f U₀ ∧ BiLip K f U₀ := by
  have hb : BiLip K f U₀ := by
    intro x hx y hy
    have hh := h.1 x (hu hx) y (hu hy)
    rw [lift_active _ (ha _ hx),lift_active _ (ha _ hy)] at hh
    exact hh
  refine ⟨⟨hb.embedding hk,fun x hx => ?_⟩,hb⟩
  obtain ⟨hd,hs,_⟩ := h.2 x (hu hx)
  refine ⟨hr _ hx,?_,fullRank_of_lift (hd.differentiableAt one_ne_zero) hs (ha _ hx)⟩
  rw [lift_formula] at hd
  simpa using hd.sub ((inactiveCL n).contDiff.contDiffAt)


end FoldManifolds
