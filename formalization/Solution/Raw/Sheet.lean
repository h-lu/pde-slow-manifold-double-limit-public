module
public import Solution.Raw.Slices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The uncorrected chart on the whole strip
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}

def bareSheet (p : Data) (n : ℕ) (e : ℝ) (k : Critical) : Chart :=
  surfaceChart 0 (last p e) (bare p n e 0 (ai p e) k) + (fun x => meanPath p e x.fst)

def uncorrected (p : Data) (n : ℕ) (e : ℝ) (k : Critical) : Raw :=
  let f := bareSheet p n e k
  ⟨f,exitTime p f,fun w => hitTime (chartMean f w)⟩

theorem bare_base (p : Data) (n : ℕ) (e : ℝ) (k : Critical) :
    base n (bareSheet p n e k) = bareSheet p n e k := by
  ext1 y
  simp only [base,bareSheet,Pi.add_apply,surfaceChart,par_fst,par_snd,bare_clip]

theorem bare_sheet_value (n : ℕ) (k : Critical) (w : W) (ht : t ∈ launchSpan p e 0) :
    bareSheet p n e k (par t w) = bare p n e 0 (ai p e) k w t + meanPath p e t := by
  exact congrArg (· + meanPath p e t) (reflected_same ht _)

theorem raw_eq (n : ℕ) (k : Critical) (w : W) (ht : t ∈ launchSpan p e 0) :
    rawPath (uncorrected p n e k) w t =
      bare p n e 0 (ai p e) k w t + meanPath p e t := bare_sheet_value _ _ _ ht

theorem raw_clip (p : Data) (n : ℕ) (e : ℝ) (k : Critical) (w : W) :
    rawPath (uncorrected p n e k) (clip n w) = rawPath (uncorrected p n e k) w :=
  funext fun t => congrFun (bare_base p n e k) (par t w)

theorem raw_clip_exit (p : Data) (n : ℕ) (e : ℝ) (k : Critical) (w : W) :
    (uncorrected p n e k).exit (clip n w) = (uncorrected p n e k).exit w :=
  congrArg (fun Y : Path => hitTime (aMean ∘ Y) p.ρ) (raw_clip p n e k w)

namespace LaunchTime
variable (d : LaunchTime p e 0) (h : ForceJets p l K b C M) (hg : EntranceData p n k)
include d h hg

theorem raw_extended (hw : ‖w‖ < 2*p.r) :
    Extended p n e 0 (last p e) (rawPath (uncorrected p n e k) w-meanPath p e) := by
  apply (d.solution h hg (ai p e) hw).2.congr_path
  intro t ht
  rw [Pi.sub_apply,raw_eq _ _ _ ht,add_sub_cancel_right]

theorem raw_initial (hw : w ∈ ballN n (2*p.r)) :
    rawPath (uncorrected p n e k) w 0 = translated p k e w := by
  rw [raw_eq _ _ _ (left_mem_Icc.mpr d.length.le),(d.solution h hg _ hw.2).1,plainSeed,
    baseLift_apply hw,hw.1,meanPath,clock,mul_zero,sub_zero,pt_add,add_zero,add_comm (ext w)]
  rfl

theorem bare_retained (hw : ‖w‖ < 2*p.r) (ht : t ∈ launchSpan p e 0) :
    retained n (bareSheet p n e k (par t w)) := by
  have hh := restrictPair_of_retained ((d.raw_extended h hg hw).fluc ht).1
  rw [Pi.sub_apply,map_sub,meanPath_restricted] at hh
  have he := sub_left_inj.mp hh
  exact ⟨congrArg WithLp.fst he,congrArg WithLp.snd he⟩

theorem bare_mean (hw : ‖w‖ < 2*p.r) (ht : t ∈ launchSpan p e 0) :
    bMean (bareSheet p n e k (par t w)) = clock p e t :=
  (d.raw_extended h hg hw).full_clock ht

theorem sheet (hd : RootDomain p δ) (hn : 0 < n) :
    ClockChart p e (last p e) (2*p.r) (lift n (bareSheet p n e k)) := by
  obtain ⟨V,hV,_⟩ := d.surface h hg hd (ai p e) hn
  obtain ⟨H,hH,hh⟩ := d.separate h hg hn (ai p e)
  refine ⟨d.small.1,d.length,fun x hx => ?_,fun x hx => ?_,H+2,by positivity,?_⟩
  · rw [lift_formula,bare_base]
    exact ((hV.extended (x := x) (wider_mem d.length hx.1) hx.2).add
      (clock_contDiff p e).contDiffAt).add (inactiveCL n).contDiff.contDiffAt
  · have hi : bMean (bareSheet p n e k x) = clock p e x.fst := d.bare_mean h hg hx.2 hx.1
    unfold lift
    rw [bare_base]
    change bMeanCL (bareSheet p n e k x + _) = _
    rw [map_add,show bMeanCL (pt 0 (ext (x.snd-clip n x.snd))) = 0 from ext_zero_apply _,add_zero]
    exact hi
  intro t ht w v hw hv
  unfold lift
  rw [bare_base]
  apply separate_lift _ _ w v (d.bare_retained h hg hw ht) (d.bare_retained h hg hv ht) hH.le
  rw [bare_sheet_value _ _ _ ht,bare_sheet_value _ _ _ ht,add_sub_add_right_eq_sub]
  exact hh t ht w v hw hv

end LaunchTime

end FoldManifolds

