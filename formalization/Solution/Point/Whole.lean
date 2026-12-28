module
public import Solution.Point.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided pairing of stopped chart images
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

structure ChartStop (p : Data) (n : ℕ) (e a K : ℝ) (f : Frame) : Prop where
  passage : ∃ c, LocalPassage p n e c f
  control : ∀ w ∈ ballN n p.r, EndControl p a e K (f.τ w) (fixedPath f w)

theorem fixed_mem (hw : w₀ ∈ ballN n p.r) (ht : t ∈ Icc 0 (m₀.τ w₀)) :
    fixedPath m₀ w₀ t ∈ manifold p n m₀ :=
  ⟨par t w₀,⟨hw,ht⟩,rfl⟩

namespace ChartStop
variable (h : ChartStop p n e a K m₀)
include h

theorem choose_time (h' : ChartStop p m e a K m₁) (hK : 0 ≤ K)
    (hw : w₀ ∈ ballN n p.r) (hw' : w₁ ∈ ballN m p.r)
    (hs : s ≤ p.h) (hd : ∀ v ∈ Icc 0 (horizon p e),
      ‖obs p s (m₀.ψ (par v w₀)-m₁.ψ (par v w₁))‖ ≤ R)
    (ht : t ∈ Icc 0 (m₀.τ w₀)) :
    ∃ t' ∈ Icc 0 (m₁.τ w₁),
      ‖obs p s (fixedPath m₀ w₀ t) - obs p s (fixedPath m₁ w₁ t')‖ ≤ (K+1)*R := by
  obtain ⟨_,ha⟩ := h.passage
  obtain ⟨_,hb⟩ := h'.passage
  obtain ⟨t',hv,hu⟩ := (h.control _ hw).compare (h'.control _ hw') hs hK
    (fun v hv => hd v ⟨hv.1,(le_min_iff.mp hv.2).1.trans (ha.time hw).2.le⟩)
    ht (hb.time hw').1.le
  exact ⟨t',hv,by rwa [← obs_sub _ hs]⟩

theorem low_distance (hK : 0 ≤ K) (hr : 0 < p.r) (hL : 0 < p.L)
    (hl : LabelControl p n e m₀) (hs : s ∈ Icc (-p.h) p.h) :
    hd p s (manifold p n m₀) (reached p n m₀) ≤
      (K+1) * (2*lengthFactor p*p.r) * rankRate p s (J p e) := by
  obtain ⟨_,ha⟩ := h.passage
  have hn := rankRate_nonneg p s (J p e)
  have hi := lengthFactor_pos p
  rw [mul_assoc]
  refine hd_upper (by positivity) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hw' := low_mem hx.1 p e
    obtain ⟨t',ht',ht⟩ := h.choose_time h hK hx.1 hw' hs.2 (fun v hv => by
      rw [obs_sub p hs.2,norm_sub_rev,← obs_sub p hs.2]
      exact hl.restore hL hv hx.1 hs le_rfl) hx.2
    exact ⟨_,ha.low_reached hw' (low_idem _ _ _) ht',ht⟩
  · exact fun x hx => ⟨x,ha.2.2.1 hx,by rw [sub_self,norm_zero]; positivity⟩

theorem whole_distance (h' : ChartStop p pde e a K m₁) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hs : s ≤ p.h) (hd : ∀ w : W, ‖w‖ < p.r → ∀ v ∈ Icc 0 (horizon p e),
      ‖obs p s (m₀.ψ (par v (clip n w))-m₁.ψ (par v w))‖ ≤ R) :
    FoldManifolds.hd p s (manifold p n m₀) (manifold p pde m₁) ≤ (K+1)*R := by
  refine hd_upper (by positivity) ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    have hw' := (Subrank.top n).ball hx.1
    obtain ⟨t',ht',ht⟩ := h.choose_time h' hK hx.1 hw' hs
      (fun v hv => by simpa only [hx.1.1] using hd x.snd hx.1.2 v hv) hx.2
    exact ⟨_,fixed_mem hw' ht',ht⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hw' := clip_mem_ballN n hx.1.2
    obtain ⟨t',ht',ht⟩ := h'.choose_time h hK hx.1 hw' hs (fun v hv => by
      rw [obs_sub p hs,norm_sub_rev,← obs_sub p hs]
      exact hd x.snd hx.1.2 v hv) hx.2
    exact ⟨_,fixed_mem hw' ht',by rw [norm_sub_rev]; exact ht⟩

end ChartStop


end FoldManifolds
