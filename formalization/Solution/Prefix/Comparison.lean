module
public import Solution.Prefix.Differentials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common infinite-rank reference gives both finite prefix comparisons
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {n k : ℕ} {e E₀ i a : ℝ} {x : D} {w : W}
  {m m' : Frame} {S : Family} {A : ℝ → ℝ}

theorem ballN_grow {r : ℝ} (hn : 0 < n) (hk : n ≤ k) (hw : w ∈ ballN n r) :
    w ∈ ballN k r := by
  refine ⟨?_,hw.2⟩
  apply eq_of_coords
  intro j
  rw [clip_apply]
  split
  · rfl
  next h =>
    have hn' : ¬keeps n (j+1) := by unfold keeps pde at *; omega
    have he := congrArg (fun v : W => v j) hw.1
    simpa only [clip_apply,ite_eq_right hn'] using he

theorem compare_finite_ref {y z z₀ : E} (hn : 0 < n) (hk : n ≤ k)
    (hi : i ≤ p.h) (hE : 0 ≤ E₀) (ha : a ≤ 0)
    (hy : ‖obs p i (y - z₀)‖ ≤ E₀ * (n:ℝ)^a)
    (hz : ‖obs p i (z - z₀)‖ ≤ E₀ * (k:ℝ)^a) :
    ‖obs p i (y-z)‖ ≤ 2*E₀*(n:ℝ)^a := by
  have hz' := hz.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (show 0 < (n:ℝ) by positivity) (by exact_mod_cast hk) ha) hE)
  rw [← sub_sub_sub_cancel_right y z z₀,obs_sub p hi]
  exact (norm_sub_le _ _).trans ((add_le_add hy hz').trans_eq (by ring))

theorem SamePrefixes.compare (hn : 0 < n) (hk : n ≤ k) (hE : 0 ≤ E₀)
    (h : SamePrefixes p n e m (S.m e n)) (h' : SamePrefixes p k e m' (S.m e k))
    (hs : PrefixComparison p S n e E₀) (hs' : PrefixComparison p S k e E₀)
    (hj : J p e ≤ n) (hx : x ∈ cylinder n (horizon p e) (2*p.r)) (hi : i ∈ Icc (-p.h) p.h) :
    let d := ‖obs p i (m.ψ x - m'.ψ x)‖
    d ≤ 2*E₀*(n:ℝ)^(i-p.h-1) ∧
    ∀ j, J p e ≤ j → 2*j ≤ n → clip j x.snd = x.snd → d ≤ 2*E₀*(n:ℝ)^(i-p.h-2) := by
  have hx' : x ∈ cylinder k (horizon p e) (2*p.r) := ⟨hx.1,ballN_grow hn hk hx.2⟩
  have hy := hs hj _ hx i hi
  have hz := hs' (hj.trans hk) _ hx' i hi
  rw [h.ψ hx,h'.ψ hx']
  refine ⟨compare_finite_ref hn hk hi.2 hE (by linarith [hi.2]) hy.1 hz.1,?_⟩
  intro j hj' h₂ hclip
  exact compare_finite_ref hn hk hi.2 hE (by linarith [hi.2]) (hy.2 _ hj' h₂ hclip)
    (hz.2 _ hj' (h₂.trans hk) hclip)

theorem SamePrefixes.start_error (hn : 0 < n) (hk : n ≤ k) (hE : 0 ≤ E₀)
    (h : SamePrefixes p n e m (S.m e n)) (h' : SamePrefixes p k e m' (S.m e k))
    (hs : StarterBounds p S n e E₀) (hs' : StarterBounds p S k e E₀)
    (hw : w ∈ ballN n (2*p.r)) (hl : low p e w = w)
    {t : ℝ} (ht : t ∈ stepInterval p e) (hi : i ∈ Icc (-p.h) p.h) :
    ‖obs p i (m.start w t - m'.start w t)‖ ≤ 2*E₀*(n:ℝ)^(i-p.h-2) := by
  have hw' := ballN_grow hn hk hw
  rw [h.start _ hw hl ht,h'.start _ hw' hl ht]
  have hy := ((hs w hw hl t ht).2.2.2 i hi).2 hn
  have hz := ((hs' w hw' hl t ht).2.2.2 i hi).2 (hn.trans_le hk)
  have h₁ : starterMap p n e (S.m e n) (par t w) = (S.m e n).start w t := by
    change (S.m e n).start (low p e (clip n w)) t = _
    rw [hw.1,hl]
  have h₂ : starterMap p k e (S.m e k) (par t w) = (S.m e k).start w t := by
    change (S.m e k).start (low p e (clip k w)) t = _
    rw [hw'.1,hl]
  rw [h₁] at hy
  rw [h₂] at hz
  exact compare_finite_ref hn hk hi.2 hE (by linarith [hi.2]) hy hz



theorem SamePrefixes.cost {η : ℝ} (hn : 0 < n) (hk : n ≤ k) (hE : 0 ≤ E₀)
    (hh : 1/2 < p.h) (hb : 0 < p.b) (he : 0 < e)
    (h : SamePrefixes p n e m (S.m e n)) (h' : SamePrefixes p k e m' (S.m e k))
    (ht : Trial p n e η A m) (hs : StarterBounds p S n e E₀) (hs' : StarterBounds p S k e E₀)
    (hu : TailBounds p n e E₀ (S.m e n)) (hv : PrefixComparison p S n e E₀)
    (hv' : PrefixComparison p S k e E₀) :
    PrefixCost p n e E₀ m m' := by
  refine ⟨h.transfer_tail hh hb he ht hu,?_,fun hj x hx i hi =>
    compare hn hk hE h h' hv hv' hj hx hi⟩
  intro w hw hl t ht'
  have h₁ := hs w hw hl t ht'
  have h₂ := (ht.1 w hw hl).2.2.2.2 t ht'
  have hu' : past p e < last p e := (past_bounds p hh e).2.trans
    (by unfold last; positivity)
  have hd := timeBox_derivative hu' (x := par t w) ⟨ht',hw.2⟩ h.starter h₂ h₁.1
  rw [hd]
  exact ⟨h₁.2.1,h₁.2.2.1,fun i hi =>
    ⟨(h₁.2.2.2 _ hi).1,start_error hn hk hE h h' hs hs' hw hl ht' hi⟩⟩


end FoldManifolds
