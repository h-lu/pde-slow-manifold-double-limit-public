module
public import Solution.Rank.Charts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first section times as functions of the full labels
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M R L t r δ d H c a u s T : ℝ}
  {S : Family} {y z v w : W} {x x' h : D} {V : Set D} {A B : Col}

def sectionTime (S : Family) (e : ℝ) (n : ℕ) := duration n (S.m e n).τ
def sectionPoint (S : Family) (e : ℝ) (n : ℕ) (w : W) := par (sectionTime S e n w) w
def sectionCol (S : Family) (e : ℝ) (n : ℕ) (w : W) :=
  fderiv ℝ (lifted S e n) (sectionPoint S e n w)
def meanAlong (S : Family) (e : ℝ) (n : ℕ) (w : W) (t : ℝ) :=
  aMean (lifted S e n (par t w))

theorem meanAlong_eq (S : Family) (e : ℝ) (n : ℕ) (w : W) :
    meanAlong S e n w = fun t => aMean ((S.m e n).ψ (par t (clip n w))) := by
  ext t
  simp [meanAlong,aMean,lifted,lift,base]

theorem aMean_le (x : E) : |aMean x| ≤ ‖x‖ :=
  (coord_le x.fst 0).trans (WithLp.norm_fst_le _ x)

theorem aMean_difference (x y : E) : |aMean x-aMean y| ≤ ‖x-y‖ := aMean_le (x-y)

theorem aMean_col (A : Col) (v : D) : |aMean (A v)| ≤ ‖A‖*‖v‖ :=
  (aMean_le _).trans (A.le_opNorm v)

theorem aMean_col_diff (A B : Col) (v : D) :
    |aMean (A v)-aMean (B v)| ≤ ‖A-B‖*‖v‖ := aMean_col (A-B) v

theorem aMean_speed_diff (A B : Col) :
    |aMean (A (par 1 0))-aMean (B (par 1 0))| ≤ ‖A-B‖ := by
  simpa only [time_norm,abs_one,mul_one] using aMean_col_diff A B (par 1 0)

theorem fixed_time_dist (a b : ℝ) (w : W) :
    dist (par a w) (par b w) = |a-b| := by rw [dist_eq_norm,par_sub,sub_self,time_norm]

structure FirstFamily (p : Data) (e c K : ℝ) (S : Family) : Prop where
  radius : 0 < p.r
  level : 0 < p.ρ
  speed : 0 < c
  pos : 0 < K
  uniform : UniformCharts (lifted S e) K (strip (horizon p e) (2*p.r))
  passage : ∀ n, LocalPassage p n e c (S.m e n)

namespace FirstFamily
variable (q : FirstFamily p e c K S)
include q

theorem large (hx : x ∈ strip (horizon p e) p.r) : x ∈ strip (horizon p e) (2*p.r) :=
  ⟨hx.1,by linarith [hx.2,q.radius]⟩

theorem control (n : ℕ) : Controlled K (lifted S e n) (strip (horizon p e) p.r) :=
  (q.uniform.1 n).mono le_rfl fun _ hx => q.large hx

theorem interval (n : ℕ) (hw : ‖w‖ < p.r) :
    sectionTime S e n w ∈ Ioo 0 (horizon p e) := by
  have hh := (q.passage n).2.2.2.1 _ (clip_mem_ballN n hw)
  exact ⟨hh.2.2.1,hh.2.2.2.1⟩

theorem nonempty : 0 < horizon p e := by
  have ht := q.interval pde (w := 0) (by simpa using q.radius)
  exact ht.1.trans ht.2

theorem point (n : ℕ) (hw : ‖w‖ < p.r) : sectionPoint S e n w ∈ strip (horizon p e) p.r :=
  ⟨Ioo_subset_Icc_self (q.interval n hw),hw⟩

theorem smooth (n : ℕ) (hw : ‖w‖ < p.r) :
    ContDiffAt ℝ 1 (sectionTime S e n) w := by
  have hi := ((q.passage n).2.2.2.1 _ (clip_mem_ballN n hw)).2.1
  have he : sectionTime S e n = duration n (S.m e n).τ ∘ clip n := by
    ext1 v; simp [sectionTime,duration]
  rw [he]
  exact hi.comp w (f := clip n) (clipCL n).contDiff.contDiffAt

theorem first (n : ℕ) (hw : ‖w‖ < p.r) :
    First (meanAlong S e n w) 0 (sectionTime S e n w) p.ρ := by
  rw [meanAlong_eq]
  exact ((q.passage n).2.2.2.1 _ (clip_mem_ballN n hw)).2.2.2.2.2.1

theorem starts (n : ℕ) (hw : ‖w‖ < p.r) : meanAlong S e n w 0 < 0 := by
  rw [meanAlong_eq]
  exact ((q.passage n).2.2.2.1 _ (clip_mem_ballN n hw)).2.2.2.2.1

theorem derivative (n : ℕ) (hw : ‖w‖ < p.r) (ht : t ∈ Icc 0 (horizon p e)) :
    HasDerivAt (meanAlong S e n w)
      (aMean (fderiv ℝ (lifted S e n) (par t w) (par 1 0))) t := by
  have ha := (aMeanCL.hasFDerivAt.comp (par t w)
    ((((q.control n).2 (par t w) ⟨ht,hw⟩).1.differentiableAt one_ne_zero).hasFDerivAt)).comp_hasDerivAt
      t (par_hasDerivAt t w)
  exact ha

theorem positive (n : ℕ) (hw : ‖w‖ < p.r) :
    c ≤ aMean (sectionCol S e n w (par 1 0)) := by
  have he := (q.derivative n hw (Ioo_subset_Icc_self (q.interval n hw))).deriv
  rw [meanAlong_eq] at he
  exact le_trans (((q.passage n).2.2.2.1 _ (clip_mem_ballN n hw)).2.2.2.2.2.2.1.2.1) he.le

theorem lower (n : ℕ) (hw : ‖w‖ < p.r) : p.ρ/K ≤ sectionTime S e n w := by
  have hi := (q.control n).1 _ (q.point n hw) (par 0 w)
    ⟨left_mem_Icc.mpr q.nonempty.le,hw⟩
  rw [sectionPoint,par_sub,sub_self,sub_zero,time_norm,abs_of_pos (q.interval n hw).1] at hi
  have ha : |meanAlong S e n w (sectionTime S e n w) - meanAlong S e n w 0| ≤
      K * sectionTime S e n w := (aMean_difference _ _).trans hi.2
  rw [(q.first n hw).2.1] at ha
  rw [div_le_iff₀ q.pos,mul_comm]
  linarith [le_abs_self (p.ρ - meanAlong S e n w 0),q.starts n hw]

theorem bound (n : ℕ) (hw : ‖w‖ < p.r) : ‖sectionCol S e n w‖ ≤ K :=
  ((q.control n).2 _ (q.point n hw)).2.2.1

end FirstFamily


end FoldManifolds
