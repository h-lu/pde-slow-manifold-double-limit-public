module
public import Solution.Entry.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entrance estimates and the inverse restricted to retained coordinates
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n l : ℕ} {e K b C M R L t r δ d : ℝ} {k : Critical} {f : Frame}
  {S : Family} {g : W → W} {y z v w : W} {x : D} {a T c C₀ : ℝ}

def slowChange (n : ℕ) (f : Frame) := (zEntry f - id) ∘ clip n
def fastChange (p : Data) (n : ℕ) (k : Critical) (f : Frame) :=
  (uEntry f - baseField p k) ∘ clip n
def entrySet (p : Data) (n : ℕ) (f : Frame) := zEntry f '' ballN n p.r

structure EntranceBounds (p : Data) (n : ℕ) (k : Critical) (f : Frame) (L : ℝ) : Prop where
  radius : 0 < p.r
  small : L ≤ 1/4
  pos : 0 ≤ L
  zero : zEntry f 0 = 0
  active : ∀ w ∈ ballN n p.r, clip n (zEntry f w) = zEntry f w
  smooth : ∀ w, ‖w‖ < p.r → ContDiffAt ℝ 1 (entryError p n k f) w
  bound : ∀ w, ‖w‖ < p.r →
    ‖entryError p n k f w‖ + ‖fderiv ℝ (entryError p n k f) w‖ ≤ L

theorem clip_tail_fixed {x : X} (hx : P n x = x) : clip n (tail x) = tail x := by
  apply eq_of_coords
  intro j
  rw [clip_apply,tail_apply]
  split
  · rfl
  · next hj => exact (P_eq_iff.mp hx (j+1) hj).symm

namespace EntranceBounds
variable (h : EntranceBounds p n k f L)
include h

theorem component (hw : ‖w‖ < p.r) (A : E →L[ℝ] W) (ha : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ContDiffAt ℝ 1 (A ∘ entryError p n k f) w ∧
    ‖(A ∘ entryError p n k f) w‖ + ‖fderiv ℝ (A ∘ entryError p n k f) w‖ ≤ L := by
  have hd := h.smooth _ hw
  refine ⟨A.contDiff.contDiffAt.comp w hd,le_trans (add_le_add (ha _)
    (show ‖fderiv ℝ (A ∘ entryError p n k f) w‖ ≤ ‖fderiv ℝ (entryError p n k f) w‖ from ?_))
    (h.bound _ hw)⟩
  rw [(A.hasFDerivAt.comp w (hd.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    (ha _).trans (ContinuousLinearMap.le_opNorm _ v)

theorem slow (hw : ‖w‖ < p.r) :
    ContDiffAt ℝ 1 (slowChange n f) w ∧
    ‖slowChange n f w‖ + ‖fderiv ℝ (slowChange n f) w‖ ≤ L := by
  rw [slowChange,entryError_slow p n k]
  exact h.component hw _ fun x =>
    (norm_tail_le x.snd).trans (WithLp.norm_snd_le _ x)

theorem fast (hw : ‖w‖ < p.r) :
    ContDiffAt ℝ 1 (fastChange p n k f) w ∧
    ‖fastChange p n k f w‖ + ‖fderiv ℝ (fastChange p n k f) w‖ ≤ L := by
  rw [fastChange,entryError_fast]
  exact h.component hw _ fun x => WithLp.norm_fst_le _ x

theorem slow_deriv (hw : ‖w‖ < p.r) : ‖fderiv ℝ (slowChange n f) w‖ ≤ L :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (h.slow hw).2

theorem fast_deriv (hw : ‖w‖ < p.r) : ‖fderiv ℝ (fastChange p n k f) w‖ ≤ L :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (h.fast hw).2

theorem jets (hw : w ∈ ballN n p.r) :
    jet n (zEntry f - id) w + jet n (uEntry f - baseField p k) w ≤ 2*L := by
  have hs := (h.slow hw.2).2
  have hf := (h.fast hw.2).2
  rw [slowChange,Function.comp_apply,hw.1] at hs
  rw [fastChange,Function.comp_apply,hw.1] at hf
  rw [two_mul]
  exact add_le_add hs hf

theorem inverse : ∃ g, LabelInverse p.r (slowChange n f) g :=
  exists_label_inverse h.radius (by simp [slowChange,h.zero]) (fun _ hw => (h.slow hw).1)
    fun _ hw => (h.slow_deriv hw).trans h.small

theorem image_active (hz : z ∈ entrySet p n f) : clip n z = z := by
  obtain ⟨w,hw,rfl⟩ := hz
  exact h.active _ hw

theorem slow_active (hw : ‖w‖ < p.r) : clip n (slowChange n f w) = slowChange n f w := by
  simp only [slowChange,Function.comp_apply,Pi.sub_apply,id_eq,clip_sub,clip_idem,
    h.active _ (clip_mem_ballN n hw)]

theorem changed_active (hw : ‖w‖ < p.r) (ha : clip n (changed (slowChange n f) w) =
    changed (slowChange n f) w) : clip n w = w := by
  rw [changed,clip_add,h.slow_active hw] at ha
  exact add_right_cancel ha

end EntranceBounds

theorem changed_eq (hw : clip n w = w) (f : Frame) :
    changed (slowChange n f) w = zEntry f w := by
  simp [changed,slowChange,hw]



namespace EntranceBounds
variable (h : EntranceBounds p n k f L)
include h

theorem image (z : W) :
    z ∈ entrySet p n f ↔ z ∈ inverseSet p.r (slowChange n f) ∧ clip n z = z := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,mem_ball_zero_iff.mpr hw.2,changed_eq hw.1 f⟩,h.active w hw⟩
  · rintro ⟨⟨w,hw,rfl⟩,ha⟩
    have he := h.changed_active (mem_ball_zero_iff.mp hw) ha
    exact ⟨w,⟨he,mem_ball_zero_iff.mp hw⟩,(changed_eq he f).symm⟩

variable (hi : LabelInverse p.r (slowChange n f) g)
include hi

theorem covers (hz : z ∈ ballN n (p.r/2)) : z ∈ entrySet p n f :=
  (h.image z).mpr ⟨hi.inside (mem_ball_zero_iff.mpr hz.2),hz.1⟩

theorem open_image : IsOpen (clip n ⁻¹' entrySet p n f) := by
  have he : clip n ⁻¹' entrySet p n f = clip n ⁻¹' inverseSet p.r (slowChange n f) := by
    ext z; simp only [mem_preimage,h.image,clip_idem,and_true]
  rw [he]
  exact hi.open_image.preimage (clipCL n).continuous

theorem output (hz : z ∈ entrySet p n f) :
    g z ∈ ballN n p.r ∧ zEntry f (g z) = z := by
  obtain ⟨hu,ha⟩ := (h.image z).mp hz
  have hw := hi.output z hu
  have he := h.changed_active hw (by rw [hi.right z hu,ha])
  exact ⟨⟨he,hw⟩,(changed_eq he f).symm.trans (hi.right z hu)⟩

omit h in
theorem on_ball (hw : w ∈ ballN n p.r) : g (zEntry f w) = w := by
  rw [← changed_eq hw.1]
  exact hi.left _ hw.2

theorem smooth_inverse (hz : z ∈ entrySet p n f) : ContDiffAt ℝ 1 (g ∘ clip n) z := by
  obtain ⟨hu,ha⟩ := (h.image z).mp hz
  exact (hi.smooth _ (show clip n z ∈ _ by rwa [ha])).comp z (clipCL n).contDiff.contDiffAt

end EntranceBounds


end FoldManifolds
