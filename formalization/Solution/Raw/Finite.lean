module
public import Solution.Raw.Stop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularity, boundedness and embedding of the stopped raw charts
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n j k m : ℕ} {K b C M e t u v s r a c d A V L H R N δ D₀ D₁ D₂ τ σ η θ : ℝ}
  {x y : X} {f g : ℝ → X} {F : Scalar} {Y Z G : Path} {w : E}
variable {v₀ : E} {c₀ D₃ H₀ : ℝ}
variable {ν : ℕ → ℝ} {B φ ψ P₀ P₁ m' : ℝ → ℝ} {κ β α ι D₄ ξ : ℝ}
variable {x' y' : X} {w' : E} {f' g' : ℝ → X}
variable {Δ T D₅ H₁ D₆ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {t' u' : ℝ}
variable {φ' ψ' χ ω₁ ω₂ : ℝ → ℝ} {a' b' c' d' s' v' τ' σ' : ℝ}
variable {P₀' W₀ W₁ : ℝ}
variable {S S' : Family} {w₀ w₁ : W} {m₀ m₁ : Frame} {B₀ E₀ T₀ R₀ c₁ c₂ R₁ : ℝ}
variable {j₀ : PathBounds z} {g₀ : ℝ → ℕ → W → W}
variable {D₇ D₈ D₉ C₀ : ℝ} {k₀ : Critical}
variable {m₂ : Raw} {v₁ : D}

theorem ClockChart.full {f : Chart} {U : Set D} (h : ClockChart p e T R (lift n f))
    (hu : U ⊆ strip T R) (ha : ∀ x ∈ U, clip n x.snd = x.snd)
    (hr : ∀ x ∈ U, retained n (f x)) :
    Embedded n f U ∧ ∀ x ∈ U, ContDiffAt ℝ 1 (lift n f) x ∧ Adjoined n f x := by
  have he : U.domRestrict f = U.domRestrict (lift n f) :=
    funext fun x => (lift_active f (ha _ x.2)).symm
  refine ⟨⟨by rw [he]; exact h.embedding hu,fun x hx => ?_⟩,fun x hx =>
    ⟨h.regular _ (hu hx),adjoined_of_split (h.diff (hu hx)) (h.split (hu hx)) (ha _ hx)⟩⟩
  refine ⟨hr _ hx,?_,fullRank_of_lift (h.diff (hu hx)) (h.split (hu hx)) (ha _ hx)⟩
  have hd := h.regular _ (hu hx)
  rw [lift_formula] at hd
  simpa using hd.sub ((inactiveCL n).contDiff.contDiffAt)

namespace RawStage
variable (h : RawStage j₀ R₀ δ M e)
include h

theorem last_bound (ht : t ∈ Icc 0 (horizon p e)) : t ∈ launchSpan p e 0 :=
  ⟨ht.1,(q.domain.horizon_steps h.rate ht).2⟩

theorem sheet (hn : 0 < n) :
    ClockChart {p with r := R₀} e (last p e) (2*R₀) (lift n (freeRaw q e n).flow) :=
  h.stamp.sheet (q.domain.withRadius R₀) (h.data n) h.stable.toRootDomain hn

theorem tube_mem (hv : v₁ ∈ domain {p with r := R₀} n (freeRaw q e n).exit) :
    v₁ ∈ strip (last p e) (2*R₀) :=
  ⟨h.last_bound (Icc_subset_Icc_right (h.fixed hv.1).time.2.le hv.2),(h.big hv.1).2⟩

theorem regular (hn : 0 < n) (hw : w₀ ∈ ballN n R₀) :
    let m := freeRaw q e n
    RegularLevel n m.flow (par 0 w₀) bMean ∧
      RegularLevel n m.flow (par (m.exit w₀) w₀) aMean ∧ ContDiffAt ℝ 1 (duration n m.exit) w₀ := by
  let m := freeRaw q e n
  have hd := h.sheet hn
  have hx := h.fixed hw
  have hc := lt_min (mul_pos z.positive h.rate) z.crossing.signs.pos
  have hi (t : ℝ) (ht : t ∈ Icc 0 (last p e)) :=
    base_diff_of_lift (hd.diff (x := par t w₀) ⟨ht,(h.big hw).2⟩)
  have hh := hd.length
  refine ⟨clock_regularLevel (p := p) hh h.rate (left_mem_Icc.mpr hh.le)
    (hi _ (left_mem_Icc.mpr hh.le)) ?_,(hx.regular hc hw.1 ?_).1,?_⟩
  · intro s hs
    change bMean (base n (bareSheet p n e (q.κ n)) _) = _
    rw [bare_base]
    exact h.stamp.bare_mean (q.domain.withRadius R₀) (h.data n) (h.big hw).2 hs
  · have hu := hd.regular _ (h.tube_mem (v₁ := par (m.exit w₀) w₀)
      ⟨hw,right_mem_Icc.mpr hx.time.1.le⟩)
    rw [lift_formula] at hu
    simpa using hu.sub ((inactiveCL n).contDiff.contDiffAt)
  · have hb : FixedExit {p with r := R₀} e (min (z.c*e) z.γ) m.flow w₀ (m.exit w₀) :=
      ⟨hx.time,hx.negative,hx.first,hx.fixed,hx.physical,hx.inside⟩
    exact hb.duration_smooth hc hw (fun x hx => hd.regular _
      ⟨h.last_bound hx.1,hx.2.trans (by
        change R₀ < 2*R₀; linarith [h.radius.1])⟩)

theorem finite (hn : 0 < n) :
    let m := freeRaw q e n
    let U := domain {p with r := R₀} n m.exit
    Embedded n m.flow U ∧ ∀ x ∈ U, ContDiffAt ℝ 1 (lift n m.flow) x ∧ Adjoined n m.flow x :=
  (h.sheet hn).full (fun _ hx => h.tube_mem hx) (fun _ hx => hx.1.1)
    (fun _ hx => h.stamp.bare_retained (q.domain.withRadius R₀) (h.data n)
      (h.tube_mem hx).2 (h.tube_mem hx).1)

theorem healthy_tube (n : ℕ) : healthy (tube {p with r := R₀} n (freeRaw q e n)) := by
  have h₀ := zero_mem_ballN n h.radius.1
  refine ⟨⟨_,par 0 0,⟨h₀,left_mem_Icc.mpr (h.fixed h₀).time.1.le⟩,rfl⟩,?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨p.d+(2*p.b+p.d),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hi := h.fixed hx.1
  obtain ⟨hf,hq⟩ := hi.inside _ hx.2
  have hc := clock_bound q.domain.entry h.rate (Icc_subset_Icc_right hi.time.2.le hx.2)
  rw [← h.clock_value hx.1 hx.2] at hc
  exact (pair_norm_le _).trans (add_le_add hf.le
    ((norm_by_mean _).trans (add_le_add hc hq.le)))

end RawStage

end FoldManifolds
