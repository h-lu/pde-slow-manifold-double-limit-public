module
public import Solution.Transport.Decay
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dominated convergence of the moving labels in the full Hilbert space
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {e t r : ℝ} {m : Frame} {x : D} {w : W}

theorem continuousOn_pack {T : Type*} [TopologicalSpace T] {S : Set T} {a : T → ℕ → ℝ}
    (v : X) (hb : ∀ t ∈ S, ∀ j, |a t j| ≤ |v j|) (hc : ∀ j, ContinuousOn (fun t => a t j) S) :
    ContinuousOn (fun t => pack (a t)) S := by
  have hm (t : T) (ht : t ∈ S) : Memℓp (a t) 2 :=
    (lp.memℓp v).mono' fun j => by simpa only [Real.norm_eq_abs] using hb t ht j
  intro t ht
  let F := fun s j => (a s j - a t j)^2
  have h : Tendsto (fun s => ∑' j, F s j) (𝓝[S] t) (𝓝 (∑' _j : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence ((hasSum_sq v).summable.mul_left (2^2))
    · intro j
      simpa using (((hc j t ht).tendsto.sub_const (a t j)).pow 2)
    · filter_upwards [self_mem_nhdsWithin] with s hs j
      simp only [F,Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
      apply sq_le_sq.mpr
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb s hs j) (hb t ht j))
  rw [tsum_zero] at h
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he := hasSum_sq (pack (a s) - pack (a t))
  simp only [lp.coeFn_sub,Pi.sub_apply,pack_apply (hm s hs),pack_apply (hm t ht)] at he
  exact (congrArg Real.sqrt he.tsum_eq).trans (Real.sqrt_sq (norm_nonneg _))

theorem high_active (hj : J p e ≤ j) (w : W) : high p e w j = ext w j := by
  have h₀ : ¬keeps (J p e) j := by have := J_pos p e; unfold keeps pde; omega
  rw [high_eq,lp.coeFn_sub,Pi.sub_apply,P_apply,ite_eq_right h₀,sub_zero]

def movingRow (p : Data) (e : ℝ) (m : Frame) (x : D) (t : ℝ) (j : ℕ) : ℝ :=
  if J p e ≤ j+1 then (m.inc x (j+1) t).snd (j+1) else x.snd j

def movingLabel (p : Data) (e : ℝ) (m : Frame) (x : D) (t : ℝ) : W :=
  pack (movingRow p e m x t)

def moveTimes (p : Data) (e : ℝ) (x : D) := Icc x.fst (horizon p e)

structure RowTransport (p : Data) (n : ℕ) (e : ℝ) (m : Frame) (x : D) : Prop where
  observe : x.fst ∈ Icc 0 (horizon p e)
  label : x.snd ∈ ballN n (2*p.r)
  rows : ∀ t ∈ moveTimes p e x, ∀ j, J p e ≤ j → keeps n j →
    let h := high p e x.snd j
    let r := e*μ p j*(t-x.fst)
    |(m.inc x j t).snd j| ≤ Real.exp (-r/2)*|h| ∧
    (p.R.g = 0 → (m.inc x j t).snd j = Real.exp (-r)*h)

variable {A : ℝ → ℝ} {k : Critical} {M E₀ K b C : ℝ} {l : ℕ}

theorem CutDomain.transport (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hs : OneStep p n e E₀ M) (hm : cutLip p l b C*M ≤ μ p (J p e)/2)
    (hc : Construction p n e A k m) (hx : x ∈ cylinder n (horizon p e) (2*p.r)) :
    RowTransport p n e m x := by
  refine ⟨hx.1,hx.2,fun t ht j hj hn => ?_⟩
  have hy := (hc.2 _ hx).increments
  have hm' := hy j
  rw [ite_eq_left ⟨hj,hn⟩] at hm'
  have hz := hy.extended (hc.1 _ (low_mem hx.2 _ _) (low_idem _ _ _)).1 j
  have hh := observation_mem h.order h.entry he.1 hx.1
  have ht' := observation_mem h.order h.entry he.1 (show t ∈ Icc 0 (horizon p e) from
    ⟨hx.1.1.trans ht.1,ht.2⟩)
  exact ⟨h.damped he hs hm hz hj hn hm'.1 hx.1 ht,fun hg => hm'.1.exact_heat hg hh ht'⟩


end FoldManifolds
