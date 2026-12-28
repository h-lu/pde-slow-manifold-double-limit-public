module
public import Solution.Match.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convergence of hit points for matched physical inputs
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

def launchPath (n : ℕ) (f : Frame) (w : W) := entranceOrbit f (f.inverse (clip n w))
def flightEnd (n : ℕ) (f : Frame) (w : W) := f.stop (entryCoord n f w)
def flightTime (n : ℕ) (f : Frame) (w : W) (α : ℝ) := (hitFrame f).hit (clip n w) α

theorem Physical.passage_time (h : Physical p n (hitFrame m₀))
    (hw : ‖w₀‖ ≤ p.r/4) (ha : α ∈ Icc 0 p.ρ) :
    flightTime n m₀ w₀ α ∈ Ioc 0 (flightEnd n m₀ w₀) ∧
    aMean (launchPath n m₀ w₀ (flightTime n m₀ w₀ α)) = α :=
  let hi := h w₀ hw α ha
  ⟨⟨hi.2.2.2.1,hi.2.2.2.2.1⟩,hi.2.2.2.2.2.1.2.1⟩

theorem Physical.launch (h : Physical p n (hitFrame m₀)) (hl : LocalPassage p n e c m₀)
    (hw : ‖w₀‖ ≤ p.r/4) (ha : 0 < p.ρ) :
    launchPath n m₀ w₀ 0 = pt (Hgraph m₀ (clip n w₀)) (atBase p (clip n w₀)) := by
  have hi := h _ hw 0 ⟨le_rfl,ha.le⟩
  have hi' : m₀.inverse (clip n w₀) ∈ ballN n p.r := hi.1
  rw [launchPath,hl.start_value hi']
  exact hi.2.2.1

theorem atHit_launch (n : ℕ) (S : Family) (e : ℝ) (w : W) (α : ℝ) :
    atHit n ((hitFamily S).m e n) w α =
    launchPath n (S.m e n) w (flightTime n (S.m e n) w α) := rfl

namespace ControlledPaths
variable (h : ControlledPaths j₀ B₀ R₀ S)
include h

theorem physical (he : e ∈ Ioc 0 S.ε₀) (n) :
    Physical (chosen p B₀ R₀) n (hitFrame (S.m e n)) :=
  h.sectionA.physical_hits h.radius.1 e he n

theorem launch (he : e ∈ Ioc 0 S.ε₀) (hw : ‖w₀‖ ≤ R₀/4) (n) :
    ∃ u, Flight z j₀.a j₀.r j₀.D₀ j₀.width e n (launchPath n (S.m e n) w₀)
      (flightEnd n (S.m e n) w₀) u :=
  (h.paths e he n).arcs _ ((h.physical he n) _ hw 0 ⟨le_rfl,q.block.tests.sections.2.1.le⟩).1

theorem launch_limit (he : e ∈ Ioc 0 S.ε₀) (hΔ : 0 < Δ) :
    ∀ᶠ n in atTop, ∀ w : W, ‖w‖ ≤ R₀/4 →
    ‖obs p (p.h-1) (launchPath n (S.m e n) w 0-launchPath pde (S.m e pde) w 0)‖ ≤ Δ := by
  obtain ⟨_,_,_,_,hg⟩ := h.passage.local_graph
  have ht : 0 ≤ horizon (chosen p B₀ R₀) e := by
    change 0 ≤ 5*p.b/(2*e)
    have := q.domain.entry
    have := he.1
    positivity
  have hs : p.h-1 ∈ Icc (-p.h) p.h := ⟨by linarith [q.domain.order],by linarith⟩
  have hi := physical_entrance_limit (h.passage.fixed e he) h.radius.1 ht (fun n => (hg e he n).2)
  filter_upwards [hi _ (half_pos hΔ),projected_tolerance q.domain.length hs
    (by linarith) (R₀/4) (half_pos hΔ)] with n hn hn' w hw
  have hx (m) := (h.physical he m).launch (hg e he m).1 hw q.block.tests.sections.2.1
  rw [hx n,hx pde,clip_pde]
  exact (observed_sum _ _ _ _).trans ((add_le_add ((norm_lower_le _ hs.2 _).trans
    (hn _ hw).2.le) (hn' w hw)).trans_eq (add_halves Δ))

set_option maxHeartbeats 800000 in
theorem hit_match (he : e ∈ Ioc 0 S.ε₀) : HitMatch (chosen p B₀ R₀) (hitFamily S) e := by
  intro δ hδ
  obtain ⟨Δ,hΔ,ht⟩ := j₀.level_tolerance hδ
  filter_upwards [h.launch_limit he hΔ,path_rank_tolerance p hΔ] with n hn hn' α ha w hw
  obtain ⟨u,h₁⟩ := h.launch he hw n
  obtain ⟨u',h₂⟩ := h.launch he hw pde
  obtain ⟨hv,hx⟩ := (h.physical he n).passage_time hw ha
  obtain ⟨hv',hx'⟩ := (h.physical he pde).passage_time hw ha
  rw [atHit_launch,atHit_launch]
  have hi : FlightPair z j₀.a j₀.r j₀.D₀ j₀.width e n pde _ _ _ _ _ _ (p.h-1) Δ :=
    ⟨h₁,h₂,h₁.toMovingFields,h₂.toMovingFields,.top n,
    ⟨by linarith [q.domain.order],by linarith⟩,hn _ hw,Or.inr hn'⟩
  exact ht hi (h.paths _ he n).small
    (Ioc_subset_Icc_self hv) (Ioc_subset_Icc_self hv') (ha.1.trans_eq hx.symm) (hx.trans hx'.symm)

theorem partC (hB : 0 < B₀)
    (ht : ∀ R ∈ Ioc 0 (R₀/4), ∀ c, Widths c →
      LowTurn (chosen p B₀ R₀) (hitFamily S) (boxInputs (chosen p B₀ R₀) R c)) :
    PartC (chosen p B₀ R₀) (hitFamily S) := by
  obtain ⟨c,_,_,_,hh⟩ := h.passage.local_graph
  exact partC_from_matching hB h.radius.1 h.small h.passage.fixed
    (fun e he => ⟨c,fun n => (hh _ he n).1⟩) (fun _ he n => h.physical he n)
    (fun _ he => h.hit_match he) ht

end ControlledPaths

end FoldManifolds
