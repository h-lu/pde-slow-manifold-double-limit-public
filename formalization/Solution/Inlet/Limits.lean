module
public import Solution.Inlet.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consequences for matched arcs and for the inner limit at fixed rank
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

theorem ArcPairing.post {F G H : Arc} (h : ArcPairing A G H)
    (hs : s ≤ p.h) (hB : ∀ x y, ‖obs p s (F x)-obs p s (G y)‖ ≤ B₀) :
    ordered p s F H ≤ ordered p s F G + A := by
  obtain ⟨π,hπ,hp⟩ := h
  rw [← sub_le_iff_le_add]
  apply le_csInf
  · exact ⟨_,Homeomorph.refl _,fun _ _ h => h,rfl⟩
  rintro _ ⟨σ,hσ,rfl⟩
  rw [sub_le_iff_le_add]
  refine FoldManifolds.ordered_le (π := σ.trans π) (hπ.comp hσ) (fun t => ?_)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (obs p s (G (σ t))) _).trans (add_le_add ?_ ?_)
  · refine le_csSup ⟨B₀,?_⟩ (mem_range_self t)
    rintro _ ⟨x,rfl⟩
    exact hB _ _
  · rw [← obs_sub p hs]
    exact (norm_obs_le _ hs _).trans (hp _)

theorem hd_of_pairing {f g : W → Arc} (hs : s ≤ p.h) (hc : 0 ≤ C)
    (h : ∀ w ∈ ballN n p.r, ArcPairing C (f w) (g w)) :
    hd p s (unionArcs p n f) (unionArcs p n g) ≤ C := by
  apply hd_upper hc
  · intro x hx
    obtain ⟨w,hw,t,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨π,_,hh⟩ := h _ hw
    refine ⟨_,unionArcs_mem hw (π t),?_⟩
    rw [← obs_sub p hs]
    exact (norm_obs_le _ hs _).trans (hh _)
  · intro x hx
    obtain ⟨w,hw,t,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨π,_,hh⟩ := h _ hw
    refine ⟨_,unionArcs_mem hw (π.symm t),?_⟩
    rw [← obs_sub p hs]
    exact (norm_obs_le _ hs _).trans (by simpa using hh (π.symm t))

theorem Paired.inner (h : Paired p S) (hh : 1/2 < p.h) (hB : 0 < p.B) (hs : s ≤ p.h)
    (hp : PassageFamily p K S) (i : Comparison) (hi : i ≠ .arcs) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun e => hd p s (points p n (S.m e n) i) (singularSet p n (S.crit n)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_delay hh).const_mul C :
      Tendsto (fun e => C*delay p e) (𝓝[>] 0) (𝓝 0))
    (Eventually.of_forall (fun _ => hd_nonneg _ _ _ _)) ?_
  filter_upwards [Ioc_mem_nhdsGT hp.selection.1.2.1.1,(J_tendsto p hB).eventually
    (eventually_ge_atTop n)] with e he hj
  have hr := hd_of_pairing hs (mul_nonneg hC.le (delay_nonneg p he.1.le)) (hc e he n)
  obtain ⟨_,hl⟩ := hp.local_passage he n
  cases i with
  | whole => rw [points,hl.low_manifold hn hj]; exact hr
  | fromEntry => exact hr
  | arcs => contradiction

end FoldManifolds
