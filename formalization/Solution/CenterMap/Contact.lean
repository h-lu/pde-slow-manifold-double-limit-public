module
public import Solution.CenterMap.Ray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The moving terminal field and the constant exit relation
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j m k : ℕ} {e a b c d A B C H K M T R N L l r u t s τ σ i : ℝ}
  {ν ν' : ℕ → ℝ} {x y z f G U V : ℝ → X} {D₀ D₁ D₂ : ℝ} {w v : X}
  {S : ℕ → Prop} {F : ℝ → ℝ}
variable {σ₀ ε δ γ κ α β θ η D P₀ R₀ D₃ D₄ : ℝ} {φ ψ : ℝ → ℝ}
  {W₀ W₁ W₂ Y Z Z₀ Z₁ X₀ X₁ : ℝ → X} {x₀ x₁ y₀ y₁ : X}
variable {c c' c₀ c₁ v₀ v₁ : W} {κ₀ : Critical} {r₀ r₁ E₀ E₁ : ℝ}
  {y₂ y₃ : E} {Δ γ₀ : ℝ} {l₀ : ℕ}
variable {Y Y' H₀ H₁ F₀ F₁ : Path} {m₀ : Frame} {d₀ : ℕ}
variable {V₀ V₁ V₂ V₃ : Path} {D₅ D₆ : ℝ}
variable {D₇ D₈ c₂ c₃ : ℝ} {v₂ v₃ : W} {F₂ G₂ : ℝ → E}

def stoppedSpeed (p : Data) (n : ℕ) (e : ℝ) (m₀ : Frame) (c : W) :=
  fderiv ℝ (starterMap p n e m₀) (par (m₀.τ c) c) (par 1 0)

namespace CenterChart
variable (g : CenterChart p d₀ n m K b C M δ N e a H u R A φ κ₀ m₀)
    (hc : c ∈ coreBall p e R)
include g hc

theorem change (hl : low p e v₀ = v₀) :
    HasDerivAt (lastField p n e m₀ ∘ centerLine c v₀)
      (rowSlope n m₀ c v₀ • stoppedSpeed p n e m₀ c +
        rootCol p n e φ κ₀ (m₀.τ c) c v₀) 0 := by
  have hd := g.move hc v₀
  rw [par_split (par (rowSlope n m₀ c v₀) v₀),par_fst,par_snd,map_add,map_smul,
    g.root.label (Ioo_subset_Icc_self (g.step hc)) (g.track hc).label (g.active hl),
    g.active hc.1] at hd
  exact hd

theorem contact (hl : low p e v₀ = v₀) :
    rowSlope n m₀ c v₀ * aMean (stoppedSpeed p n e m₀ c) +
      quadFast p n e φ κ₀ c v₀ (m₀.τ c) 0 = 0 := by
  have hd := aMeanCL.hasFDerivAt.comp_hasDerivAt _ (g.change hc hl)
  have he : (fun _ : ℝ => p.ρ) =ᶠ[𝓝 0] aMeanCL ∘ lastField p n e m₀ ∘ centerLine c v₀ := by
    filter_upwards [centerLine_eventually (g.open_mem hc).2 v₀] with s hs
    have hv := centerLine_low hc.1 hl s
    have hx := (g.first hv hs).2.1
    simp only [Function.comp_apply,lastField,duration,clip_low g.rank hv]
    exact hx.symm
  have hi := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
  rw [map_add,map_smul,smul_eq_mul] at hi
  exact hi

theorem velocity_time :
    HasDerivAt (fun t => starterMap p n e m₀ (par t c)) (stoppedSpeed p n e m₀ c) (m₀.τ c) := by
  have ht := (g.path_diff hc).hasFDerivAt.comp_hasDerivAt (m₀.τ c) (par_hasDerivAt (m₀.τ c) c)
  exact ht

theorem root_time :
    HasDerivAt (rootPath p n e φ κ₀ c) (stoppedSpeed p n e m₀ c) (m₀.τ c) := by
  apply (g.velocity_time hc).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (g.time hc).1 (g.time hc).2] with s hs
  exact (g.start_value hc.1 (g.open_mem hc).2 (Ioo_subset_Icc_self hs)).symm

theorem speed_lower : u ≤ aMean (stoppedSpeed p n e m₀ c) := by
  have hh := (g.passage.2.2.2.1 _ (g.open_mem hc)).2.2.2.2.2.2.1.2.1
  have hd : HasDerivAt (fun t => aMean (m₀.ψ (par t c))) (aMean (stoppedSpeed p n e m₀ c))
      (m₀.τ c) := by
    refine (aMeanCL.hasFDerivAt.comp_hasDerivAt _ (g.velocity_time hc)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (g.time hc).1 (g.time hc).2] with s hs
    rw [g.fixed_value hc.1 (g.open_mem hc).2 (Ioo_subset_Icc_self hs),Function.comp_apply]
    change aMean _ = aMean _
    simp [aMean,meanPath]
  exact hh.trans_eq hd.deriv

end CenterChart

end FoldManifolds
