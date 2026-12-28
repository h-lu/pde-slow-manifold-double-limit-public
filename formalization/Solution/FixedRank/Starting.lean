module
public import Solution.FixedRank.Remainders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite test controls all velocities, label variations and common-label errors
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


namespace BandRank
variable (q : BandRank p l K b C M e H N δ R S T)
  (h : ∀ n, BandPlan p l n K b C M e H N D₀ S)
include q h

variable {E₀ E₁ : ℝ}
  (hE : 0 ≤ E₀) (hr : 2*E₀ ≤ E₁)
  (hf : ∀ n, 0 < n → ∀ m ≥ n, PrefixCost p n e E₀ (S.m e n) (S.m e m))
include hE hr hf

theorem tested_start (n : ℕ) : StarterBounds p S n e E₁ := by
  have hb : E₀ ≤ E₁ := by linarith
  intro w hw hl s hs x₀ A₀
  have hv := q.start_limit h hw.2 hs
  have ht := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1 + (J p e:ℝ)^2)
  refine ⟨((h n).base w hw hl s hs).1,?_⟩
  have hl' (m) (hm : J p e ≤ m) : w ∈ ballN m (2*p.r) :=
    (Subrank.finite (J_pos _ _) hm).ball ⟨hl,hw.2⟩
  have hh (m) (hm : J p e ≤ m) :=
    (hf m ((J_pos _ _).trans_le hm) m le_rfl).2.1 w (hl' m hm) hl s hs
  by_cases hn : n = pde
  · subst n
    refine ⟨(le_of_tendsto (hv.2 (par 1 0)).norm ?_).trans ht,fun hu =>
      (le_of_tendsto (hv.2 (par 1 0)).norm ?_).trans hb,fun i hi =>
        ⟨fun u => ?_,fun h₀ => by exact (lt_irrefl 0 h₀).elim⟩⟩
    · filter_upwards [eventually_ge_atTop (J p e)] with m hm using (hh m hm).1
    · filter_upwards [eventually_ge_atTop (J p e)] with m hm using (hh m hm).2.1 hu
    · refine (le_of_tendsto (((obs_continuous hi.2).tendsto _).comp (hv.2 (par 0 u))).norm
        ?_).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      filter_upwards [eventually_ge_atTop (J p e)] with m hm using ((hh m hm).2.2 i hi).1 u
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have h₁ := (hf n hn' n le_rfl).2.1 w hw hl s hs
  refine ⟨h₁.1.trans ht,fun hu => (h₁.2.1 hu).trans hb,fun i hi =>
    ⟨fun u => ((h₁.2.2 i hi).1 u).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)),
      fun _ => ?_⟩⟩
  have hh' := hv.1.const_sub ((S.m e n).start w s)
  simp only [starterMap,par_fst,par_snd,clip_pde,hl] at hh'
  dsimp only [x₀,starterMap,par_fst,par_snd]
  rw [hw.1,hl]
  refine (le_of_tendsto (((obs_continuous hi.2).tendsto _).comp hh').norm ?_).trans
    (mul_le_mul_of_nonneg_right hr (by positivity))
  filter_upwards [eventually_ge_atTop n] with m hm
  have hm' := (Subrank.finite hn' hm).ball hw
  simpa only [Function.comp_apply,hm'.1,hl] using
    ((hf n hn' m hm).2.1 w hw hl s hs |>.2.2 i hi).2

end BandRank

end FoldManifolds
