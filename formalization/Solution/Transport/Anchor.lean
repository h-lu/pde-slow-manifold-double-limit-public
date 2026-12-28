module
public import Solution.Transport.Constants
public import Solution.Tangent.Hits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identification of the anchored passage and both stopping times at zero
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n l : ℕ} {K b C e t u a c : ℝ} {A : ℝ → ℝ} {m : Frame}
  {k : Critical} {d : Bounds} {S : Family}

theorem First.congr_on {f g : ℝ → ℝ} (h : First f t u a) (hg : EqOn g f (Icc t u)) :
    First g t u a :=
  ⟨h.1,(hg (right_mem_Icc.mpr h.1)).trans h.2.1,fun _ hs =>
    (hg (Ico_subset_Icc_self hs)).trans_lt (h.2.2 _ hs)⟩

theorem Prescription.zero (h : Prescription p n e m (par t 0)) :
    m.ψ (par t 0) = meanPath p e t + m.start 0 t := by
  have hz : high p e (par t 0).snd = 0 := by simp [high,low]
  have hy (j : ℕ) : m.inc (par t 0) j = 0 := by
    have hj := h.increments j
    split at hj
    · exact hj.2.2 (by rw [hz]; rfl)
    · exact hj
  have he : pt 0 0 = 0 := rfl
  have hh := h.sum
  rw [atObservation,hz] at hh
  simp only [FoldManifolds.centered,hy,Pi.zero_apply,lp.coeFn_zero,zero_smul,he,sub_self,
    tsum_zero,add_zero,par_snd,par_fst,low,clip_zero] at hh
  exact sub_eq_iff_eq_add'.mp hh

theorem Starter.zero_path (hs : Starter p n e A k m) (hg : FrozenGraph p n d k)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (hr : 0 < p.r)
    (hu : u ∈ stepInterval p e) (ho : ScalarOrbit p e (past p e) u A)
    (ha : ∀ t ∈ Icc (past p e) u, |A t| ≤ p.d) :
    EqOn (m.start 0) (scalarLift A) (Icc (past p e) u) := by
  obtain ⟨h₁,h₂⟩ := hs 0 (zero_mem_ballN _ (by positivity)) (clip_zero _)
  apply Extended.unique h.order h.length h.cutoff h.scale he.1.le
    (h₁.restrict le_rfl hu.1 hu.2) (ho.extended h he hu ha n)
  have h₀ : U k (flat p.b) = flat (ub p) := hg.2.2.2.2.2.2.2.2.2.2.1
  rw [h₂,atBase,vOf,ext_zero,add_zero,h₀,scalarLift]
  have ht : flat (A (past p e) - ub p) = flat (A (past p e)) - flat (ub p) :=
    flatLI.map_sub _ _
  rw [ht,add_sub_cancel]

theorem Construction.zero_chart (hc : Construction p n e A k m) (hg : FrozenGraph p n d k)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b) (hr : 0 < p.r)
    (hu : u ∈ Icc 0 (horizon p e)) (ho : ScalarOrbit p e (past p e) u A)
    (ha : ∀ t ∈ Icc (past p e) u, |A t| ≤ p.d) (ht : t ∈ Icc 0 u) :
    m.ψ (par t 0) = pt (flat (A t)) (flat (clock p e t)) := by
  have hs := hc.1.zero_path hg h he hr (observation_mem h.order h.entry he.1 hu) ho ha
  have hp := hc.2 (par t 0) ⟨⟨ht.1,ht.2.trans hu.2⟩,zero_mem_ballN _ (by positivity)⟩
  rw [hp.zero,hs ⟨(past_bounds p h.order e).2.le.trans ht.1,ht.2⟩,
    meanPath,scalarLift,pt_add,zero_add,add_zero]

theorem LocalPassage.anchor (hp : LocalPassage p n e c m)
    (hr : 0 < p.r) (hu : S.endA e ∈ Icc 0 (horizon p e))
    (hf : First (S.A e) 0 (S.endA e) p.ρ)
    (hc : ∀ t ∈ Icc 0 (S.endA e), m.ψ (par t 0) = pt (flat (S.A e t)) (flat (clock p e t))) :
    Anchored p S e m := by
  have hz := zero_mem_ballN n hr
  have hi := hp.2.2.2.1 _ hz
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 (S.endA e)) : aMean (m.ψ (par t 0)) = S.A e t := by
    simp [hc t ht,aMean]
  have hτ := hi.2.2.2.2.2.1.unique (hf.congr_on (fun _ ht => h₁ _ ht))
  have hd : par 0 0 ∈ domain p n m.τ := ⟨hz,left_mem_Icc.mpr hi.2.2.1.le⟩
  have hs := hp.2.2.2.2 _ hd
  have hl (t : ℝ) (ht : t ∈ Icc 0 (S.endA e)) : m.lab (par 0 0) t = 0 := by
    have hb := (hs.2.2.1.2.2.1 t ⟨ht.1,ht.2.trans hu.2⟩).2.1
    exact norm_le_zero_iff.mp (hb.trans_eq norm_zero)
  refine ⟨hτ,hs.2.2.2.2.1.2.unique (hf.congr_on ?_),fun t ht => ⟨hl t ht,hc t ht⟩⟩
  intro t ht
  change aMean (m.ψ (par t (m.lab (par 0 0) t))) = _
  rw [hl t ht,h₁ t ht]


end FoldManifolds
