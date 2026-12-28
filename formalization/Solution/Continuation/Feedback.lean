module
public import Solution.Continuation.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resolvent feedback with the fast diagonal removed exactly
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {e τ t L R H D A B M N b x : ℝ} {j k : ℕ} {F X₀ : Path}
variable {af as₀ : ℝ → ℝ}

def selectedFast (k : ℕ) (w : E) := w.fst k • fastUnit k

theorem selectedFast_norm (w : E) (k : ℕ) : ‖selectedFast k w‖ = |w.fst k| := by
  rw [selectedFast,norm_smul,Real.norm_eq_abs,fastUnit_norm,mul_one]

theorem selectedSlow_remove (w : E) (k j : ℕ) :
    selectedSlow j (w-selectedFast k w) = selectedSlow j w := by
  simp [selectedSlow,selectedFast,fastUnit_smul]

theorem BandGate.remove_both (g : BandGate p e j L R H D)
    (hk : CloseFast p e j k) (w : E) :
    ‖w - selectedFast k w - selectedSlow j w‖ ≤
    ‖selectRows (farFast p e j) w.fst‖ + ‖selectRows (farSlow j) w.snd‖ := by
  have he : CloseFast p e j = (· = k) := funext fun m => propext
    ⟨fun hm => hm.unique g.length g.parameter g.row hk,fun e => e.symm ▸ hk⟩
  refine (pair_norm_le _).trans (add_le_add ?_ ?_)
  · simp only [WithLp.sub_fst,selectedFast,fastUnit_smul,pt_fst,selectedSlow,sub_zero]
    rw [← selectRows_single,selectRows_compl_sub]
    unfold farFast
    rw [he]
  · simp only [WithLp.sub_snd,selectedFast,fastUnit_smul,pt_snd,sub_zero,selectedSlow]
    rw [← selectRows_single,selectRows_compl_sub]
    exact le_rfl

structure BandFeedback (p : Data) (e : ℝ) (j : ℕ) (L R D : ℝ) (X₀ F : Path) : Prop where
  total : ∀ t ∈ stepInterval p e, ‖F t‖ ≤ L*‖X₀ t‖
  slow : ∀ t ∈ stepInterval p e, |(F t).snd j| ≤ e*L*‖X₀ t‖
  fast : ∀ k, CloseFast p e j k → ∃ a,
    RowFactor (past p e) (last p e) (fastGap p e j k) (D^6) a ∧
    ∀ t ∈ stepInterval p e, |(F t).fst k - a t * (X₀ t).fst k| ≤
      L*‖X₀ t - selectedFast k (X₀ t) - selectedSlow j (X₀ t)‖ +
      R*rowDecay p j*‖selectedSlow j (X₀ t)‖

theorem BandFeedback.drive {G : Path}
    (h : BandFeedback p e j L R D X₀ (G-F)) (g : BandGate p e j L R H D)
    (hτ : τ ∈ stepInterval p e) (hc : Continuous G)
    (hx : X₀ = mixedInverse p e τ j x G) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hi : |x| + N ≤ D^2*M)
    (hf : Charge p e j (D^12*M) (D^12*(rowDecay p j*M)) (N+D^12*(rowDecay p j*M)) F) :
    ∃ af as₀, BandDrive p e j L R D τ x M N G X₀ af as₀ := by
  obtain ⟨f,hf₀,hf'⟩ := hf.fast
  obtain ⟨s,hs,hs'⟩ := hf.slow
  refine ⟨f,s,hτ,hc,hx,hm,hn,hi,fun t ht => ?_,hf₀,hs,fun k hk => ?_,fun t ht => ?_⟩
  · rw [mul_add]
    exact (norm_le_norm_sub_add _ (F t)).trans (add_le_add
      ((h.total t ht).trans (mul_le_mul_of_nonneg_right
        (g.lip_le.trans (g.raise (by decide))) (norm_nonneg _))) (hf.total t ht))
  · obtain ⟨a,ha,hb⟩ := h.fast k hk
    refine ⟨a,ha,fun t ht => ?_⟩
    have he := hb _ ht
    rw [Pi.sub_apply,WithLp.sub_fst,lp.coeFn_sub,Pi.sub_apply,sub_right_comm] at he
    linarith only [he,abs_sub_abs_le_abs_sub ((G t).fst k - a t*(X₀ t).fst k) ((F t).fst k),
      hf' _ ht k hk,mul_le_mul_of_nonneg_left (g.remove_both hk (X₀ t)) g.lip]
  · have he := h.slow t ht
    rw [Pi.sub_apply,WithLp.sub_snd,lp.coeFn_sub,Pi.sub_apply,mul_assoc] at he
    linarith only [he,abs_sub_abs_le_abs_sub ((G t).snd j) ((F t).snd j),hs' _ ht]

end FoldManifolds

