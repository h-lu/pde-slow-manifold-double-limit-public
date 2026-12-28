module
public import Solution.PulseWitness.Older
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rank interval may cross the critical scale by a positive amount
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}
variable {q : PreparedModel p} {z : Corridor q} {j₀ : PathBounds z} {t' u'' : ℝ}

variable {D₇ D₈ ε₀ R₁ D₉ : ℝ} {ε : ℕ → ℝ} {ν₀ : ℕ → ℕ}


def BandWitnesses (p : Data) (S : Family) :=
  ∀ R ∈ Ioc 0 (p.r/4), ∀ γ > 0, ∃ η > 0, ∀ᶠ e in 𝓝[>] (0:ℝ),
    ∀ n, RankBand p γ η e n → RotationWitness p S e n R

theorem FixedPaired.witnesses (h : FixedPaired j₀ p.B R₀ S)
    (hB : 1 ≤ p.B) (hD : D₃ ∈ Ioc 0 (Real.exp (-1))) (hf : FlatPair p.R)
    (hi : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (past p e) (S.endA e), |S.A e t| ≤ p.d)
    (ho : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ n,
      ObservedStart (chosen p p.B R₀) n e (S.A e) (S.crit n) (S.m e n))
    (hQ : QuadCase (chosen p p.B R₀)) (hflat : p.R = flatReaction p.B D₃)
    (hb : SmoothBox (chosen p p.B R₀) q.l q.K q.b q.C)
    (hd : RootDomain (chosen p p.B R₀) δ)
    (ht : ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ H, HeatFamily (chosen p p.B R₀) q.l q.K q.b q.C q.M δ N e H S) :
    BandWitnesses (chosen p p.B R₀) S := by
  intro R hR γ hγ
  have hg : ForceJets (chosen p p.B R₀) q.l q.K q.b q.C q.M := q.domain.resize R₀
  have hπ := hQ.hπ
  have hr : 0 < R₀ := h.radius.1
  have hR' : R ≤ R₀/4 := hR.2
  have hs : R₀ ≤ p.d/2 := by linarith [show 2*R₀ ≤ p.d from hb.radius]
  obtain ⟨L,h₀⟩ := hQ.choose_space
  obtain ⟨D₀,h₁⟩ := bend_space (chosen p p.B R₀)
  obtain ⟨R₁,hx,hy,h₃⟩ := (h₀.and (h₁.and (Ioc_mem_nhdsGT
    (show 0 < R/4 from div_pos hR.1 (by norm_num))))).exists
  have hR₁ : R₁ < R₀ := by linarith [h₃.2]
  obtain ⟨D₁,hD₁,hc⟩ := h.ranked_centers hB hD hf hi ho hx hR₁ hy δ N
  obtain ⟨d,hd'⟩ := exists_nat_gt (5*p.b/γ)
  have hm := ((div_lt_iff₀ hγ).mp hd').le
  obtain ⟨U,hU,hhigh⟩ := hb.all_ranks hg hd hπ hB (d*2)
  obtain ⟨σ,_,hm'⟩ := rotation_control hg hπ hB hr hU hD j₀.age z.positive N δ S.C₀
  have hw := h.toFixedPaths.from_center hQ hB hD hs hR h₃ hD₁ hy hhigh hm N
  refine ⟨D₁/4,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.passage.selection.1.2.1.1,hc,ht,hm',hw,
    slow_box_of_flat hg hflat hB hD,band_ready hπ hB hg.entry hγ] with
    e he hec het hem hew ha hh n hn
  obtain ⟨H,hH⟩ := het
  have hband := hh hn ha (drive_pos hB hD.1 he.1)
  obtain ⟨_,_,u,hu,hu'⟩ := hec he hband hH
  exact hew he hn hband hH hem u hu hu'

end FoldManifolds
