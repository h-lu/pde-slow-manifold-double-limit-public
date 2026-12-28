module
public import Solution.Waves.Window
public import Solution.Passage.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform spatial and temporal margin for the two possible starting times
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}

structure WaveReserve (p : Data) (l : ℕ) (K b C M e τ u T δ : ℝ) (A : ℝ → ℝ) : Prop
    extends WaveWindow p l K b C M e τ T A where
  gap : 0 < δ
  room : ∀ t ∈ Icc τ T, |A t|+δ ≤ p.d
  origin : A 0 = ai p e
  time : 0 < u
  exit : First A 0 u p.ρ
  later : u+δ ≤ T

theorem ForceJets.reserve (h : ForceJets p l K b C M) (hs : Sections p) (hr : Admissible p.R) :
    ∃ δ > 0, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ τ ∈ Icc (past p e) 0, -(e^2) ≤ τ →
      ∃ A u T, WaveReserve p l K b C M e τ u T δ A := by
  obtain ⟨A₀,V₀,L₀,B₀,q⟩ := hs.sectionBox
  obtain ⟨R,hR,D,hD,r,hr',hp⟩ := hs.passages hr (lt_min q.upper hs.2.2.1)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hR.2
  let δ := min (p.d-R) ((r-p.ρ)/C)
  have hc := h.budget.2.1
  have hδ : 0 < δ := lt_min (sub_pos.mpr h₂) (div_pos (sub_pos.mpr hr'.1) hc)
  have hμ := μ_pos p h.length Nat.one_pos
  have hL : 0 < μ p 1/4-L₀ := by linarith [q.gap,q.rate]
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hp,Ioc_mem_nhdsGT h.entry,Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4),
    Ioc_mem_nhdsGT (sub_pos.mpr q.vertical),tiny_mul C hL,
    tiny_mul (μ p 1+waveDrag p C) (by positivity : 0 < μ p 1/4)]
    with e he he' he'' hv hf hg τ hτ hτ'
  obtain ⟨A,u,T,hu⟩ := he _ ⟨hτ',hτ.2⟩
  have hi := hu.prepared.2.2.2
  have ht : T ∈ launchSpan p e τ := by
    refine ⟨hτ.2.trans (hi.2.1.trans hu.larger.1).le,hu.early.trans ?_⟩
    exact div_le_div_of_nonneg_right (by linarith [h.entry]) he'.1.le
  have hw : WaveWindow p l K b C M e τ T A := by
    refine ⟨⟨he',by linarith [he''.2],hτ⟩,h,ht,fun t h => (hu.range t h).2.1,
      fun t h => ((hu.range t h).1.trans h₂),?_,he''.2,by rw [mul_comm]; exact hg.le⟩
    intro t hst
    have ha := (hu.range t hst).1
    have h₀ := (past_bounds p h.order e).1.trans (hτ.1.trans hst.1)
    have hu₀ : t*e ≤ 2*p.b := (le_div_iff₀ he'.1).mp (hst.2.trans hu.early)
    have hv' : |clock p e t| ≤ p.b+e := by
      rw [clock,abs_le]
      constructor <;> linarith [he'.1,mul_le_mul_of_nonneg_left h₀ he'.1.le]
    have h₃ := q.slope (ha.trans h₁).le (hv'.trans (by linarith [hv.2]))
    have h₄ := h.scalar_parameter (h.extra.scalar.1.partial norm_eU)
      (by rw [abs_of_pos he'.1]; exact he'.2 : |e| ≤ p.b) (ha.trans h₂).le
      (hv'.trans (by linarith [he'.2]))
    rw [abs_of_pos he'.1] at h₄
    change partialScalar p.R.f eU (A t,clock p e t,e) ≤ _
    change |partialScalar p.R.f eU (A t,clock p e t,0)| < L₀ at h₃
    linarith only [(abs_lt.mp h₃).2,(abs_le.mp h₄).2,hf]
  refine ⟨A,u,T,hw,hδ,fun t ht => ?_,hu.prepared.2.2.1,hi.2.1,hi.1,?_⟩
  · linarith only [(hu.range t ht).1,show δ ≤ p.d-R from min_le_left _ _]
  have hz := hw.motion (right_mem_Icc.mpr ht.1) ⟨hτ.2.trans hi.2.1.le,hu.larger.1.le⟩
  rw [hu.hit.2.1,hi.1.2.1,abs_of_pos (sub_pos.mpr hr'.1),
    abs_of_pos (sub_pos.mpr hu.larger.1)] at hz
  have hd : δ ≤ T-u := (min_le_right _ _).trans ((div_le_iff₀ hc).mpr (by rwa [mul_comm]))
  linarith only [hd]

theorem WaveReserve.initial (h : WaveReserve p l K b C M e τ u T δ A)
    (hh : Homogeneous p e H τ t φ) : A τ = φ τ := by
  have hu : 0 ≤ T := by linarith [h.time,h.later,h.gap]
  have hs : ScalarOrbit p e τ 0 A :=
    fun _ ht => h.scalar _ (Icc_subset_Icc_right hu ht)
  have hf : ScalarOrbit p e τ 0 φ :=
    fun _ ht => (hh.2.2.2.2.2.2 _ (Icc_subset_Icc_right hh.2.2.2.2.1.le ht)).1
  exact hs.backward hf (fun _ ht =>
    (h.extra.scalar.1.2 _ (h.in_box (Icc_subset_Icc_right hu ht))).1)
    (h.origin.trans hh.2.2.1.symm) (left_mem_Icc.mpr h.start.2)

end FoldManifolds

