module
public import Solution.Budgeted.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strong induction for the observed prefix derivatives
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
namespace JetStrip
variable (q : JetStrip p l n b C e i E₀ T f F x u)
  (g : BandChain p l b C M e H N (2*p.r)) (h : ForceJets p l K b C M)
include q g h

theorem band_block
    (hp : ∀ j ∈ Ico (J p e) m, JetBound p n e i f F x u j (prefixJetCost p l b C M H N E₀*T))
    (ht : t ∈ stepInterval p e) :
    ‖jetBlock p n e i f F x u (J p e) m t‖ ≤
      (prefixJetCost p l b C M H N E₀*T)/2 + 4*columnUniform p l b C M H*T := by
  let P := prefixJetCost p l b C M H N E₀*T
  let v := fun j => restoreWeight p e x.fst m j t • jetRemainder p n e i f F x u j t
  have hc (j) (hj : j ∈ Ico (J p e) m) :
      ResponseColumn p e j (N^36) (columnUniform p l b C M H)
        P |lower p i (activeHigh p n e u) j| |activeHigh p n e x j| 0 (v j) :=
    (q.band_column g h hj.1 (hp j hj) ht).scale g.parameter.1.le g.assembly.exp_nn (q.band_budget_nn g)
      le_rfl (restoreWeight_bound p g.parameter.1.le _ _ hj.2)
  have hs := ResponseColumn.sum g.initial.order g.initial.length g.parameter.1 (J_pos p e)
    g.assembly.exp_nn g.assembly.uniform (q.band_budget_nn g)
    (direction_size q.order.2 n e u _ _ q.label) (high_size q.domain n _ _)
    (.const_zero _ _) hc
  refine hs.trans ?_
  linarith only [mul_le_mul_of_nonneg_right g.assembly.decay (q.band_budget_nn g),
    mul_le_mul_of_nonneg_right g.assembly.radius (q.band_budget_nn g)]

theorem band_prefix_estimate (hm : J p e ≤ m) :
    JetBound p n e i f F x u m (prefixJetCost p l b C M H N E₀*T) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t ht
    let w := pastWeight p e x.fst (m-1) t
    let z := fun r => obs p i (shiftedColumn p n e f F x u r t)
    have hw : 0 ≤ w := (pastWeight_pos _ _ _ _ _).le
    have hb := q.band_block g h (m := m) (fun j hj => ih j hj.2 hj.1) ht
    have hs := q.band_edge g h.toCutDomain le_rfl m t
    have h₀ := edgeCost_nn g.initial.length g.initial.entry g.initial.pos
    have hs' := hs.trans (mul_le_of_le_one_right (mul_nonneg h₀ q.nn)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast J_pos p e)
        (neg_nonpos.mpr (deltaH_pos p g.initial.order).le)))
    have hd : ‖w • (z m-z (J p e))‖ ≤ (prefixJetCost p l b C M H N E₀*T)/2 +
        4*columnUniform p l b C M H*T + edgeCost p N*T := by
      unfold w z
      rw [← obs_sub p q.order.2,← jetBlock_eq q.order.2 hm]
      exact (norm_add_le _ _).trans (add_le_add hb hs')
    have h₁ := (mul_le_mul_of_nonneg_right
      (pastWeight_antitone p g.parameter.1.le x.fst t (Nat.sub_le_sub_right hm 1))
      (norm_nonneg (z (J p e)))).trans (q.starter t ht)
    have h₂ : w*|u.fst| ≤ T :=
      (mul_le_of_le_one_left (abs_nonneg _) (pastWeight_le _ _ _ _ _)).trans q.time
    have h₃ := norm_le_norm_sub_add (w • z m) (w • z (J p e))
    rw [← smul_sub] at h₃
    simp only [norm_smul,Real.norm_of_nonneg hw] at h₃ hd
    change w*(|u.fst| + ‖z m‖) ≤ _
    change w * ‖z (J p e)‖ ≤ _ at h₁
    unfold prefixJetCost at hd ⊢
    linarith only [h₁,h₂,h₃,hd]

theorem band_centered_bound (hm : J p e ≤ m) (hr : m ≤ r) :
    ‖obs p i (fderiv ℝ (centeredPrefix p n e f r) x u -
      fderiv ℝ (centeredPrefix p n e f m) x u)‖ ≤ bandTail p l b C M H N E₀*T*logLoss p m := by
  have hv (j : ℕ) (hj : j ∈ Ico m r) := q.band_column g h (hm.trans hj.1)
    (q.band_prefix_estimate g h (hm.trans hj.1)) (wide_step q.domain)
  have h₀ := (J_pos p e).trans_le hm
  have hh := ResponseColumn.remainder g.initial.order g.initial.length g.parameter.1 h₀
    g.assembly.exp_nn (q.band_budget_nn g) (.const_zero m r) hv
  rw [q.jets.block_eq q.domain q.order.2 h₀ hr]
  refine (norm_add_le _ _).trans ((add_le_add hh (q.band_edge g h.toCutDomain hm r x.fst)).trans ?_)
  have h₁ := edgeCost_nn g.initial.length g.initial.entry g.initial.pos
  have hv := mul_le_mul_of_nonneg_left (log2_lower h₀)
    (mul_nonneg (mul_nonneg h₁ q.nn) (by positivity : 0 ≤ (m:ℝ)^(-deltaH p)))
  unfold bandTail logLoss
  linarith only [hv]

end JetStrip


end FoldManifolds

