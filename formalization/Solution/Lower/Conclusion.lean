module
public import Solution.Lower.Uniform
public import Solution.Initial.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The same choice realizes the two noncommuting tangent limits
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}

variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {B₀ R₀ : ℝ}

theorem ControlledPaths.tangent (h : ControlledPaths j₀ B₀ R₀ S) (hB : 1 ≤ B₀)
    (hb : relativeThreshold p q.l q.b q.C q.cost ≤ B₀)
    (hd : RootStability (chosen p B₀ R₀) δ N) :
    PartC (chosen p B₀ R₀) (hitFamily S) := by
  obtain ⟨r,hr,s,_,hf⟩ := h.level_family hB hb
  refine h.partC (zero_lt_one.trans_le hB) fun R hR _ hc => ?_
  have hu : ForceJets (chosen p B₀ R₀) q.l q.K q.b q.C q.M :=
    (q.domain.exponent B₀).withRadius R₀
  exact low_turn hu q.reaction hB hd h.passage.selection.1.entrances
    (mul_pos (by norm_num) j₀.age) hr hf hR.1 hc

theorem localized_hits {P : Data → Family → Prop}
    (hP : LocalResult (fun p S => P p (hitFamily S))) : LocalResult P := by
  intro h L hh hL R hR χ hχ
  filter_upwards [hP h L hh hL R hR χ hχ] with d hd
  filter_upwards [hd] with s hs
  obtain ⟨C,hC,hc⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with B hB
  refine ⟨hB.1,?_⟩
  filter_upwards [hB.2] with r hr
  obtain ⟨S,hS,hg⟩ := hr
  exact ⟨hitFamily S,hS,hg⟩

theorem local_tangent {P : Data → Family → Prop}
    (hP : ∀ {p : Data} (q : PreparedModel p), q.branch.A ≤ q.block.Y →
      ∀ᶠ B in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {S : Family} {z : Corridor q} {j₀ : PathBounds z},
        PairedPaths j₀ B r S → ∀ᶠ E in 𝓝[>] (0:ℝ),
          ABC (chosen p B r) (hitFamily (S.narrow E)) →
            P (chosen p B r) (hitFamily (S.narrow E))) :
    LocalResult P := by
  refine localized_hits (local_paired fun {p} q hq => ?_)
  filter_upwards [hP q hq,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (relativeThreshold p q.l q.b q.C q.cost)] with B hb hB h₀
  have hs : Sections {p with B := B} := q.block.tests.sections
  have hf := q.domain.exponent B
  obtain ⟨δ,_,N,_,hg⟩ := hs.root_stability hf.order hf.length hf.alg
  filter_upwards [hb,hg] with r hr hd S z j₀ h
  filter_upwards [hr h,Ioc_mem_nhdsGT h.small] with E hE he h₁ h₂
  exact hE ⟨h₁.hitFamily,h₂.hitFamily,(h.narrow he).tangent hB h₀ hd⟩

end FoldManifolds

