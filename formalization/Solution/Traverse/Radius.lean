module
public import Solution.Traverse.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A fluctuation radius with strict room for uniform perturbations
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T h : ℝ} {f g : ℝ → ℝ}
variable {S : Family} {w z : W} {m : Frame} {N E₀ P₀ D₀ U c₀ : ℝ}

structure ExitRadius (p : Data) (r H d s : ℝ) : Prop where
  pos : 0 < s
  left : -d + s < ub p
  negative : ub p + 2*s < 0
  wave : coupledGain H (2*p.b) * (2*s) < r/2
  room : 6*s < r
  small : s < p.ρ/2
  right : p.ρ+s < d

namespace CrossingControl
variable (q : CrossingControl p l K b C M A V L r H d σ c B)
include q

theorem radius : ∃ s, ExitRadius p r H d s := by
  have h₁ := (abs_lt.mp ((le_max_left _ _).trans_lt q.signs.size)).1
  have h₂ := q.signs.sections.negative
  have h₃ : ∀ᶠ s in 𝓝[>] (0:ℝ), coupledGain H (2*p.b) * (2*s) < r/2 :=
    ((show Continuous (fun s : ℝ => coupledGain H (2*p.b) * (2*s)) by fun_prop).continuousAt
      (x := 0) |>.eventually (gt_mem_nhds (by simpa using half_pos q.positive))).filter_mono
        nhdsWithin_le_nhds
  have h₄ : 0 < min (min (ub p + d) (-ub p/2)) (min (r/6) (min (p.ρ/2) (d-p.ρ))) :=
    lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith [q.positive]) (lt_min (half_pos q.signs.sections.2.1)
        (sub_pos.mpr q.signs.rho)))
  obtain ⟨s,hs,hs',h₅⟩ := (h₃.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 _ from
    Ioo_mem_nhdsGT h₄)).exists
  simp only [lt_min_iff] at h₅
  exact ⟨s,hs',by linarith,by linarith,hs,by linarith,h₅.2.2.1,by linarith⟩

theorem near (hs : ExitRadius p r H d s) (hx : ‖x-rootState p‖ ≤ s) :
    aMean x ∈ Ioo (-d) (-s) ∧
      coupledGain H (2*p.b)*waveSize x < r/2 := by
  have hi := abs_le.mp ((aMean_difference x (rootState p)).trans hx)
  rw [aMean_root] at hi
  have hw := wave_lip x (rootState p)
  rw [wave_root] at hw
  have hp := zero_le_one.trans (q.gain_one (show 0 ≤ 2*p.b by linarith [q.jets.entry]))
  exact ⟨⟨by linarith [hs.left],by linarith [hs.negative]⟩,
    (mul_le_mul_of_nonneg_left (by linarith) hp).trans_lt hs.wave⟩

theorem perturbed_inside (hs : ExitRadius p r H d s) (hx : |aMean x| ≤ d)
    (hw : waveSize x < r/2) (hy : ‖y-x‖ ≤ s) :
    waveSize y ≤ r ∧ ‖y.fst‖ < p.d ∧ ‖Q y.snd‖ < p.d := by
  have h₁ := wave_lip y x
  have h₂ := norm_le_norm_sub_add y.fst x.fst
  have h₃ : ‖y.fst-x.fst‖ ≤ s := (WithLp.norm_fst_le _ (y-x)).trans hy
  have h₄ := (split_norm x.fst).trans (add_le_add hx (wave_fast x))
  exact ⟨by linarith [hs.room,hs.pos],by linarith [q.margin,hs.room,hs.pos],
    by linarith [wave_slow y,q.margin,hs.room,hs.pos,q.signs.width]⟩

theorem speed (he : e ∈ Ioc 0 r) (ht : t ∈ stepInterval p e)
    (h₁ : aMean x = p.ρ) (h₂ : bMean x = clock p e t) (hv : |clock p e t| ≤ p.b)
    (hs : clock p e t < σ) (hw : waveSize x ≤ r)
    (hi : ‖x.fst‖ < p.d ∧ ‖Q x.snd‖ < p.d) : c ≤ mode p p.R.f e x 0 := by
  have hy := q.jets.regular ⟨he.1,he.2.trans q.entry⟩ ht (x-meanPath p e t)
  rw [cutPoint_restore q.jets.cutoff q.jets.scale hi.1.le hi.2.le h₂] at hy
  have ha : |aMean x| ≤ d := by rw [h₁,abs_of_pos q.test.sections.2.1]; exact q.signs.rho.le
  have hb : |bMean x| ≤ p.b := h₂ ▸ hv
  have hm := q.mean_error ⟨ha.trans q.mean,hb.trans q.test.vertical.le,hw,
    (abs_of_pos he.1).trans_le he.2⟩ (ha.trans q.signs.scale.le)
    (hb.trans (by linarith [q.jets.entry])) hy
  rw [h₁,h₂] at hm
  have hp := q.signs.right p.ρ ⟨by linarith [q.test.sections.2.1],q.signs.rho.le⟩ _
    ⟨(abs_le.mp hv).1,hs.le⟩
  linarith [(abs_le.mp hm).1,q.error]

end CrossingControl

end FoldManifolds

