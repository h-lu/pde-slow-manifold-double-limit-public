module
public import Solution.Tangent.Hits
public import Solution.Tangent.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical matching of the full and truncated entrance coordinates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n : ℕ} {k : Critical} {m : Frame} {C e : ℝ} {w : W} {S : Family}

def fullLabel (n : ℕ) (m : Frame) (w : W) := m.inverse (clip n w) + (w - clip n w)

theorem EntryGraph.inverse_zero (h : EntryGraph p n e C k m) (hr : 0 < p.r) :
    m.inverse 0 = 0 := by simpa only [h.2.2.1] using (h.2.2.2.2.1 _ (zero_mem_ballN n hr)).1

theorem EntryGraph.inverse_bound (h : EntryGraph p n e C k m) (hr : 0 < p.r)
    (hw : ‖w‖ ≤ p.r / 4) : ‖m.inverse (clip n w)‖ ≤ p.r/3 := by
  have hz := h.1 (clip_mem_ballN n (show ‖w‖ < p.r/2 by linarith))
  have h₀ := h.1 (zero_mem_ballN n (half_pos hr))
  have hi := (h.2.2.2.2.2.1 _ hz).2.2.2.2 0 h₀
  rw [h.inverse_zero hr,sub_zero,sub_zero] at hi
  linarith [norm_clip_le n w]

theorem EntryGraph.fullLabel_active (h : EntryGraph p n e C k m) (hr : 0 < p.r)
    (hw : ‖w‖ ≤ p.r/4) : clip n (fullLabel n m w) = m.inverse (clip n w) := by
  have hz := h.1 (clip_mem_ballN n (show ‖w‖ < p.r/2 by linarith))
  rw [fullLabel,clip_add,clip_orth,add_zero]
  exact (h.2.2.2.2.2.1 _ hz).1.1

theorem EntryGraph.fullLabel_small (h : EntryGraph p n e C k m) (hr : 0 < p.r)
    (hw : ‖w‖ ≤ p.r/4) : ‖fullLabel n m w‖ < p.r := by
  have hi := h.inverse_bound hr hw
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  linarith [norm_sub_le w (clip n w),norm_clip_le n w]

theorem EntryGraph.lift_entrance (h : EntryGraph p n e C k m) (hr : 0 < p.r)
    (hw : ‖w‖ ≤ p.r/4) :
    (lift n m.ψ (par 0 (fullLabel n m w))).fst = Hgraph m (clip n w) ∧
    tail (lift n m.ψ (par 0 (fullLabel n m w))).snd = w := by
  have hz := h.1 (clip_mem_ballN n (show ‖w‖ < p.r/2 by linarith))
  have hi := (h.2.2.2.2.2.1 _ hz).2.1
  simp only [lift,base,par_fst,par_snd,h.fullLabel_active hr hw]
  constructor
  · exact add_zero _
  · change tailCL ((m.ψ (par 0 (m.inverse (clip n w)))).snd +
      ext (fullLabel n m w - m.inverse (clip n w))) = w
    rw [map_add,tailCL_apply,tailCL_apply,tail_ext]
    change zEntry m (m.inverse (clip n w)) + _ = _
    rw [hi,fullLabel,add_sub_cancel_left,add_sub_cancel]

theorem tail_lipschitz (u v : E) : ‖tail u.snd - tail v.snd‖ ≤ ‖u-v‖ := by
  rw [← tailCL_apply,← tailCL_apply,← map_sub]
  exact (norm_tail_le _).trans (WithLp.norm_snd_le _ (u-v))

theorem pde_lift_eq (f : Chart) (x : D) : lift pde f x = f x := lift_active _ (clip_pde _)

theorem physical_entrance_comparison {k' : Critical} {m' : Frame}
    (h : EntryGraph p n e C k m) (h' : EntryGraph p pde e C k' m') (hr : 0 < p.r)
    (hw : ‖w‖ ≤ p.r/4) :
    let x := par 0 (fullLabel n m w)
    ‖fullLabel n m w - m'.inverse w‖ ≤ 4/3 * ‖lift n m.ψ x - lift pde m'.ψ x‖ := by
  intro x
  have hz : fullLabel n m w ∈ ballN pde p.r := ⟨clip_pde _,h.fullLabel_small hr hw⟩
  have hy : w ∈ ballN pde (p.r/2) := ⟨clip_pde _,by linarith⟩
  have hi := (h'.2.2.2.2.2.1 _ (h'.1 hy)).2.2.2.2 _ (mem_image_of_mem (zEntry m') hz)
  rw [(h'.2.2.2.2.1 _ hz).1,norm_sub_rev] at hi
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ht := tail_lipschitz (lift n m.ψ x) (lift pde m'.ψ x)
  rw [(h.lift_entrance hr hw).2,pde_lift_eq] at ht
  rw [pde_lift_eq]
  exact ht

theorem physical_entrance_limit (h : FixedParameter p S e) (hr : 0 < p.r)
    (h₀ : 0 ≤ horizon p e) (hg : ∀ n, EntryGraph p n e C (S.crit n) (S.m e n)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ w : W, ‖w‖ ≤ p.r/4 →
      ‖fullLabel n (S.m e n) w - (S.m e pde).inverse w‖ < δ ∧
      ‖Hgraph (S.m e n) (clip n w) - Hgraph (S.m e pde) w‖ < δ := by
  obtain ⟨K,hK,_,hu,_⟩ := h
  intro δ hδ
  let η := δ/(2*(K+1))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 2*(K+1)*η = δ := mul_div_cancel₀ _ (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu.2.1 η hη] with n hn w hw
  let m := S.m e n
  let m' := S.m e pde
  let x := par 0 (fullLabel n m w)
  let y := par 0 (m'.inverse w)
  have hx : x ∈ strip (horizon p e) (2*p.r) :=
    ⟨⟨le_rfl,h₀⟩,((hg n).fullLabel_small hr hw).trans (by linarith)⟩
  have hy : y ∈ strip (horizon p e) (2*p.r) := by
    have hi := (hg pde).inverse_bound hr hw
    rw [clip_pde] at hi
    exact ⟨⟨le_rfl,h₀⟩,hi.trans_lt (by linarith)⟩
  have hd : ‖lift n m.ψ x - lift pde m'.ψ x‖ < η := by
    rw [norm_sub_rev,← dist_eq_norm]; exact hn x hx
  have hi : ‖fullLabel n m w - m'.inverse w‖ < 2*η :=
    (physical_entrance_comparison (hg n) (hg pde) hr hw).trans_lt (by
      change 4/3 * ‖lift n m.ψ x - lift pde m'.ψ x‖ < 2*η
      linarith)
  refine ⟨hi.trans (by nlinarith [mul_pos hK hη]),?_⟩
  have hc := ((hu.1 pde).1 x hx y hy).2
  have hxy : ‖x-y‖ < 2*η := by
    dsimp only [x,y]
    rw [par_sub,sub_self,par_norm]
    exact hi
  have hb : ‖lift n m.ψ x - lift pde m'.ψ y‖ < δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (lift pde m'.ψ x) _).trans_lt
      (by linarith [mul_lt_mul_of_pos_left hxy hK])
  have hv : ‖(lift n m.ψ x).fst - (lift pde m'.ψ y).fst‖ < δ :=
    lt_of_le_of_lt (WithLp.norm_fst_le _ (lift n m.ψ x - lift pde m'.ψ y)) hb
  rw [pde_lift_eq,((hg n).lift_entrance hr hw).1] at hv
  exact hv


end FoldManifolds

