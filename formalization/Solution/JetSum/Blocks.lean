module
public import Solution.Boundary.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Telescoping the shifted columns and centering at the observation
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

def jetBlock (p : Data) (n : ℕ) (e i : ℝ) (f : Frame) (F : ℕ → D → Path)
    (x u : D) (m r : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.Ico m r, restoreWeight p e x.fst r j t • jetRemainder p n e i f F x u j t

theorem jetBlock_eq (hi : i ≤ p.h) (hm : m ≤ r) (n : ℕ) (e : ℝ) (f : Frame)
    (F : ℕ → D → Path) (x u : D) (t : ℝ) :
    jetBlock p n e i f F x u m r t + edgeBlock p n e i f x u m r t =
      pastWeight p e x.fst (r-1) t • obs p i
        (shiftedColumn p n e f F x u r t - shiftedColumn p n e f F x u m t) := by
  simp only [jetBlock,edgeBlock,jetRemainder,Function.comp_apply,Pi.sub_apply,obs_sub p hi,
    smul_sub,Finset.sum_sub_distrib,sub_add_cancel,jetDiff,tilting,obs_smul hi,restoreWeight_tilt,
    ← Finset.smul_sum]
  simp only [← obsCL_apply hi,← map_sum]
  rw [← smul_sub,← map_sub,← Finset.sum_sub_distrib,
    Finset.sum_Ico_sub (fun j => shiftedColumn p n e f F x u j t) hm,map_sub,smul_sub]

theorem restore_self (p : Data) (e τ : ℝ) (r j : ℕ) : restoreWeight p e τ r j τ = 1 := by
  simp [restoreWeight,pastWeight]

def centeredPrefix (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (j : ℕ) : Chart :=
  evalPrefix p n e f j - ⇑(ptSlow ∘L projectionCL j ∘L activeHigh p n e)

theorem centeredPrefix_apply (p : Data) (n : ℕ) (e : ℝ) (f : Frame) (j : ℕ) (x : D) :
    centeredPrefix p n e f j x = readPrefix p n e f j x x.fst - pt 0 (P j (activeHigh p n e x)) :=
  rfl

namespace PrefixJets
variable (hq : PrefixJets p n e f F) (hx : x ∈ wideSet p e)
include hq hx

theorem centered_smooth (j : ℕ) : ContDiffAt ℝ 1 (centeredPrefix p n e f j) x :=
  (hq.smooth hx j).sub (ptSlow ∘L projectionCL j ∘L activeHigh p n e).contDiff.contDiffAt

theorem centered_derivative (j : ℕ) (u : D) :
    fderiv ℝ (centeredPrefix p n e f j) x u =
      shiftedColumn p n e f F x u j x.fst - ptSlow (P j (activeHigh p n e u)) := by
  let L := ptSlow ∘L projectionCL j ∘L activeHigh p n e
  have hd := ((hq.smooth hx j).differentiableAt one_ne_zero).hasFDerivAt.sub L.hasFDerivAt
  rw [centeredPrefix,hd.fderiv,sub_apply,hq.derivative hx]; rfl

theorem selected (hi : i ≤ p.h) (j : ℕ) (u : D) :
    selectedSlow j (jetRemainder p n e i f F x u j x.fst) =
      obs p i (ptSlow (activeHigh p n e u j • axis j)) := by
  by_cases hj : J p e ≤ j ∧ keeps n j
  · rw [jetRemainder,Function.comp_apply,← obs_selected_comm hi,selectedSlow,Pi.sub_apply,
      WithLp.sub_snd,lp.coeFn_sub,Pi.sub_apply,hq.row hx hj u,jetEdge,edgeLift_snd (wide_step hx),
      ite_eq_left rfl,sub_zero]
    rfl
  rw [hq.idle_row hx hj u (wide_step hx) hi,activeHigh_apply,
    high_inactive (clip_mem_ballN n (r := ‖u.snd‖+1) (by linarith)) hj,zero_smul,
    map_zero,obs_zero hi]
  simp [selectedSlow,show pt 0 0 = 0 by rfl]

theorem block_eq (hi : i ≤ p.h) (hm : 0 < m) (hr : m ≤ r) (u : D) :
    obs p i (fderiv ℝ (centeredPrefix p n e f r) x u - fderiv ℝ (centeredPrefix p n e f m) x u) =
      (∑ j ∈ Finset.Ico m r, (jetRemainder p n e i f F x u j x.fst -
        selectedSlow j (jetRemainder p n e i f F x u j x.fst))) + edgeBlock p n e i f x u m r x.fst := by
  have hb := jetBlock_eq hi hr n e f F x u x.fst
  simp only [jetBlock,restore_self,one_smul,pastWeight,tilt_self,min_self] at hb
  rw [hq.centered_derivative hx,hq.centered_derivative hx,sub_sub_sub_comm,obs_sub p hi,← hb,
    Finset.sum_sub_distrib,add_sub_right_comm,← map_sub,P_sum hm,P_sum (hm.trans_le hr)]
  simp only [hq.selected hx hi,Finset.sum_Ico_eq_sub _ hr,← obsCL_apply hi,map_sum,map_sub]

end PrefixJets

end FoldManifolds
