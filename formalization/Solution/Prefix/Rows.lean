module
public import Solution.Prefix.Column
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low and high labels and centering at the prescribed observation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n j : ℕ} {e τ r C E₀ : ℝ} {Z : Path} {Y : ℕ → Path} {w : W}

theorem clip_comm (n m : ℕ) (w : W) : clip n (clip m w) = clip m (clip n w) := by
  apply eq_of_coords
  intro j
  simp only [clip_apply]
  split <;> split <;> rfl

theorem low_mem (hw : w ∈ ballN n r) (p : Data) (e : ℝ) : low p e w ∈ ballN n r := by
  exact ⟨by rw [low,clip_comm,hw.1],(clip_mem_ballN _ hw.2).2⟩

@[simp] theorem low_idem (p : Data) (e : ℝ) (w : W) : low p e (low p e w) = low p e w :=
  clip_idem _ w

theorem high_eq (p : Data) (e : ℝ) (w : W) : high p e w = ext w - P (J p e) (ext w) := by
  rw [← ext_clip]
  exact extLI.map_sub w _

theorem high_inactive (hw : w ∈ ballN n r) (hj : ¬(J p e ≤ j ∧ keeps n j)) :
    high p e w j = 0 := by
  rw [high_eq,lp.coeFn_sub,Pi.sub_apply,P_apply]
  by_cases h : J p e ≤ j
  · have hn : ¬keeps n j := fun hh => hj ⟨h,hh⟩
    have hh := congrArg (fun u : X => u j) (ext_clip n w)
    simp only [hw.1,P_apply,ite_eq_right hn] at hh
    simp [hh]
  · rw [ite_eq_left (show keeps (J p e) j from Or.inr (lt_of_not_ge h)),sub_self]

theorem observation_mem (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e)
    (hτ : τ ∈ Icc 0 (horizon p e)) : τ ∈ stepInterval p e := by
  refine ⟨(past_bounds p hh e).2.le.trans hτ.1,hτ.2.trans ?_⟩
  unfold horizon last
  field_simp
  linarith

def centered (τ : ℝ) (v : X) (Y : ℕ → Path) (j : ℕ) : E :=
  Y j τ - pt 0 (v j • axis j)

theorem OneStep.columns (h : OneStep p n e E₀ C) (hτ : τ ∈ Icc 0 (horizon p e))
    (ht : τ ∈ stepInterval p e) (hw : w ∈ ballN n r)
    (hz : Extended p n e (past p e) (last p e) Z)
    (hy : Increments p n e τ (high p e w) Z Y) :
    ColumnControl p E₀ (high p e w) (centered τ (high p e w) Y) := by
  intro j i hi
  have hj := hy j
  split at hj
  next hk =>
    have hb := hy.extended hz j
    obtain ⟨V,hV,_,hv⟩ := h τ hτ j hk.1 hk.2 _ hb.continuous
      (fun _ ht => hb.fluc ht) (high p e w j)
    have h₀ := (hv τ ht).2 i hi |>.2
    have he := hj.2.1 V hV ht
    have h₁ : (Y j τ).snd j = high p e w j := hj.1.1
    simpa only [sub_self,mul_zero,Real.exp_zero,one_smul,h₁,centered,he,rowDecay] using h₀
  next hk =>
    have h₀ : pt 0 0 = 0 := rfl
    simp only [centered,hj,Pi.zero_apply,high_inactive hw hk,zero_smul,h₀,sub_self,obs_zero hi.2,
      norm_zero,abs_zero,mul_zero,le_refl]


end FoldManifolds
