module
public import Solution.SlowSquare.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low terminal data of the infinite forward observation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n k j m : ℕ} {e a b d l r u s t τ i T N C K V R : ℝ}
  {x y z f g G L : ℝ → X} {v w : X} {Y Z H F Y' Z' : Path} {m₀ : Frame}
  {c c' w₀ w₁ : W} {α : ℝ → ℝ} {κ : Critical} {ν : ℕ → ℝ}

theorem Prescription.terminal_slow {v₀ : D} (h : Prescription p pde e m₀ v₀)
    (hπ : p.L = Real.pi) (he : 0 < e) (ht : v₀.fst ≤ last p e)
    (hc : TendstoUniformlyOn (prefixPath p e m₀ v₀) Y atTop (Icc v₀.fst (last p e)))
    (hj : j < J p e) : (Y (last p e)).snd j =
      (m₀.start (low p e v₀.snd) (last p e)).snd j := by
  have hi (k : ℕ) : (m₀.inc v₀ k (last p e)).snd j = 0 := by
    have hk := h.1 k
    by_cases ha : J p e ≤ k ∧ keeps pde k
    · rw [ite_eq_left ha] at hk
      have hw := hk.1
      rcases j.eq_zero_or_pos with rfl|hj'
      · exact (hw.fluc (right_mem_Icc.mpr hw.2.2.choose_spec.choose_spec.2.2.1.1)).2
      have hb := ((hw.2.1 j (Or.inl rfl)).2 hj' (by omega))
      have hu : e*μ p j < e*μ p k := by
        rw [μ_pi p hπ,μ_pi p hπ]
        exact mul_lt_mul_of_pos_left (sq_lt_sq' (by
          have hk' : (0:ℝ) < k := by exact_mod_cast hj'.trans (hj.trans_le ha.1)
          linarith [Nat.cast_nonneg (α := ℝ) j]) (by exact_mod_cast hj.trans_le ha.1)) he
      simpa only [ite_eq_right (not_le.mpr hu)] using hb
    rw [ite_eq_right ha] at hk
    simp [hk]
  have hs (k : ℕ) : slowRow j (prefixPath p e m₀ v₀ k (last p e)) =
      (m₀.start (low p e v₀.snd) (last p e)).snd j := by
    rw [prefixPath,Pi.add_apply,Finset.sum_apply,map_add,map_sum,
      Finset.sum_eq_zero (fun k _ => show slowRow j (m₀.inc v₀ k (last p e)) = 0 from hi k),
      add_zero]
    rfl
  exact tendsto_nhds_unique (((slowRow j).continuous.tendsto _).comp
    (hc.tendsto_at (right_mem_Icc.mpr ht))) (tendsto_const_nhds.congr (fun k => (hs k).symm))

end FoldManifolds

