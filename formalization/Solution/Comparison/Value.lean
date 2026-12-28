module
public import Solution.Comparison.Assemble
public import Solution.Prefix.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common-label comparison at the observation time, including the supported-input gain
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j k l : ℕ} {e τ t i K b C M H D a d P₀ U : ℝ}
  {Y Z Y' Z' F G : Path}

variable {S : Family} {f : Frame} {x : FoldManifolds.D} {w : W} {E₀ R : ℝ}

theorem norm_high_le (p : Data) (e : ℝ) (w : W) : ‖high p e w‖ ≤ ‖w‖ := by
  rw [high_eq,← norm_ext w]
  apply norm_le_of_coords
  intro j
  rw [lp.coeFn_sub,Pi.sub_apply,P_apply]
  split <;> simp

theorem high_supported (p : Data) (e : ℝ) (hw : clip k w = w) :
    P k (high p e w) = high p e w := by
  rw [high,← ext_clip,show clip k (w-low p e w) = w-low p e w from by
    rw [clip_sub,hw,low,clip_comm,hw]]

theorem Prescription.supported (h : Prescription p n e f x) (hk : 0 < k) (hw : clip k x.snd = x.snd) :
    f.ψ x = meanPath p e x.fst + prefixPath p e f x k x.fst := by
  let v := high p e x.snd
  have hv : P k v = v := high_supported p e hw
  have h₀ (j : ℕ) : FoldManifolds.centered x.fst v (f.inc x) (j+k) = 0 := by
    have ha : v (j+k) = 0 := P_eq_iff.mp hv _ (by simp [keeps,pde,hk.ne'])
    have hy := h.increments (j+k)
    have hy' : f.inc x (j+k) = 0 := by
      split at hy
      · exact hy.2.2 ha
      · exact hy
    simp only [FoldManifolds.centered,hy',Pi.zero_apply,ha,zero_smul,show pt 0 0 = 0 by rfl,sub_zero]
  have hu := atObservation_tail hk h.centered.summable (f.start (low p e x.snd))
  rw [← h.sum] at hu
  change f.ψ x - meanPath p e x.fst - prefixPath p e f x k x.fst - pt 0 (v - P k v) =
    ∑' j, FoldManifolds.centered x.fst v (f.inc x) (j+k) at hu
  simp only [hv,sub_self,show pt 0 0 = 0 by rfl,sub_zero,h₀,tsum_zero,sub_eq_zero] at hu
  exact sub_eq_iff_eq_add'.mp hu

namespace ChainGate
variable (g : ChainGate p l b C M e H D (2*p.r)) (h : ForceJets p l K b C M)
  (hc : ∀ n, Construction p n e (S.A e) (S.crit n) (S.m e n))
  (hE : 0 ≤ E₀) (hs : StarterBounds p S n e E₀)
include g h hc hE hs

theorem compare_value (hk : k ∈ Icc (J p e) n) (hx : x ∈ cylinder n (horizon p e) (2*p.r))
    (hw : clip k x.snd = x.snd) (hi : i ∈ Icc (-p.h) p.h)
    (hU : 1 ≤ U) (hgap : ∀ j ∈ Ico (J p e) k, e*μ p n ≤ U*slowGap p e j n) :
    ‖obs p i ((S.m e n).ψ x - (S.m e pde).ψ x)‖ ≤
      rankBound p l b C e H D E₀ * ((n:ℝ)^(i-p.h-2)*U) := by
  have hn := (J_pos p e).trans_le hk.1
  have hl := low_mem hx.2 p e
  have ha := low_idem p e x.snd
  have hm := (hc n).2 _ hx
  have hm' := (hc pde).2 x ⟨hx.1,(Subrank.top n).ball hx.2⟩
  rw [hm.supported hn hw,hm'.supported hn hw,add_sub_add_left_eq_sub]
  refine g.compare_prefix h (g.initial.observe hx.1) hm.increments hm'.increments
    ((hc n).1 _ hl ha).1 ((hc pde).1 _ ((Subrank.top n).ball hl) ha).1
    (Subrank.top n) hk hi ((norm_high_le p e _).trans hx.2.2.le) hU hgap hE ?_
  intro t ht
  have h₀ := ((hs _ hl ha t ht).2.2.2 i hi).2 (hn.trans_le hk.2)
  simp only [starterMap,par_snd,hl.1,ha,par_fst] at h₀
  exact h₀

theorem prefix_comparison (hr : 2*rankBound p l b C e H D E₀ ≤ R) : PrefixComparison p S n e R := by
  intro hn x hx i hi
  have hn' := (J_pos p e).trans_le hn
  have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have h₁ := g.omitted_nn.trans (g.rank_le hE)
  have h₂ := Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) (i-p.h-1)
  have h₃ := Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) (i-p.h-2)
  constructor
  · refine (g.compare_value h hc hE hs ⟨hn,le_rfl⟩ hx hx.2.1 hi h₀
      (fun _ hj => slowGap_generic p g.parameter.1.le hj.2)).trans ?_
    rw [← Real.rpow_add_one (by positivity : (n:ℝ) ≠ 0),show i-p.h-2+1 = i-p.h-1 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr,h₁]) h₂.le
  intro k hk hk' hw
  refine (g.compare_value h hc hE hs ⟨hk,by omega⟩ hx hw hi (by norm_num : (1:ℝ) ≤ 2)
    (fun j hj => slowGap_supported p g.parameter.1.le (by have := hj.2; omega))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hr h₃.le]

end ChainGate

end FoldManifolds
