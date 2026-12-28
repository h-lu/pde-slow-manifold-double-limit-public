module
public import Solution.Extension.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of the complete finite tests with the original exponent and sections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j : ℕ} {K A V L a v u t s e E₀ B C D r δ : ℝ}
  {b : ℝ → ℝ} {R : Reaction} {x y : BoxPoint} {w z : E} {f g : Scalar}
variable {Y Z G : Path} {τ σ c H η D₀ : ℝ} {m m' : Frame} {P₀ : ℝ → ℝ}
  {k : Critical} {d : Bounds} {S : Family} {w₀ w₁ : W} {x₀ : FoldManifolds.D}
namespace RangeExtension
variable (h : RangeExtension p A V E₀ R) (hr : RangeBox p E₀)
include h hr

theorem homogeneous_reaction (he : e ∈ Ioc 0 E₀) (ht : t ∈ stepInterval p e) (ha : |a| ≤ p.d) :
    R.f (a,clock p e t,e) = p.R.f (a,clock p e t,e) := by
  have hs : (0:ℝ) ∈ spatial p := ⟨by linarith [hr.length],by linarith [hr.length]⟩
  have hv := hr.full he ht (w := pt (flat a) 0) (by rfl) hs
  change (field p (FoldManifolds.cut p (flat a)) 0,field p (flat (clock p e t) + FoldManifolds.cut p 0) 0,e) ∈ _ at hv
  rw [cut_inside p hr.cutoff hr.radius (by simpa using ha : ‖flat a‖ ≤ p.d),
    cut_inside p hr.cutoff hr.radius (by simpa using hr.radius.le : ‖(0:X)‖ ≤ p.d),
    add_zero,field_flat,field_flat] at hv
  exact (h.cut _ hv).1

theorem orbits (hs : SectionBox p A V L b) (hb : 1 ≤ p.B) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ B, entryRoot (viaReaction p R) e (B 0) →
      ScalarOrbit (viaReaction p R) e (past p e) 0 B →
      entryRoot p e (B 0) ∧ ScalarOrbit p e (past p e) 0 B := by
  have hd := h.sections hr hs
  obtain ⟨D,hD,C,_,ρ,_,hp⟩ := hd.passages h.admissible hd.2.2.1
  filter_upwards [hp,h.entry hr hs,Ioc_mem_nhdsGT hr.time.1] with e he he' he₀ B hB ho
  obtain ⟨y,u,t,hy⟩ := he _ (past_short (p := p) hr.order hb he₀.1)
  have hu := hy.prepared.backward (fun _ _ => h.fast.contDiffAt) hB ho
  refine ⟨he' ▸ hB,fun s hs => ?_⟩
  have ht := hr.zero_time he₀.1
  have hh := (hy.range s ⟨hs.1,hs.2.trans hy.hit.1⟩).1
  have h₁ : R.f (B s,clock p e s,e) = p.R.f (B s,clock p e s,e) :=
    h.homogeneous_reaction hr he₀ ⟨hs.1,hs.2.trans ht.2⟩
      (by rw [← hu hs]; exact (hh.trans hD.2).le)
  rw [← h₁]
  exact ho s hs

theorem finite_costs (hs : SectionBox p A V L b) (hK : AlgebraBound p K)
    (hf : FiniteCosts p) : FiniteCosts (viaReaction p R) := by
  obtain ⟨hb,C₀,h₀,C,hc,η,hη,ζ,hζ,ht⟩ := hf
  have hu : ∀ᶠ x in 𝓝[>] (0:ℝ), |ub p| + K*x ≤ A :=
    ((show Continuous (fun x : ℝ => |ub p| + K*x) by fun_prop).continuousAt (x := 0) |>.eventually
      (eventually_le_nhds (by simpa using (le_max_left _ _).trans_lt hs.upper))).filter_mono
        nhdsWithin_le_nhds
  have hv : ∀ᶠ r in 𝓝[>] (0:ℝ), p.b + K*(2*r) ≤ V :=
    ((show Continuous (fun r : ℝ => p.b + K*(2*r)) by fun_prop).continuousAt (x := 0) |>.eventually
      (eventually_le_nhds (by simpa using hs.vertical))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hd,hδ⟩ := (hu.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hη))).exists
  refine ⟨hb,C₀,h₀,C,hc,δ,hδ.1,ζ,hζ,?_⟩
  filter_upwards [ht,hv] with r ht hv
  filter_upwards [ht,h.orbits hr hs hb,Ioc_mem_nhdsGT hr.time.1] with e ht ho he
  refine ⟨ht.1,fun n hn => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht.2 n hn
  have h' := h.resize r
  have hr' := hr.resize r
  refine ⟨h'.row_cost hr' he h₁,h'.step_cost hr' he h₂,fun B hB ho' m hm j hj m' hm' => ?_⟩
  obtain ⟨ha,hu⟩ := ho B hB ho'
  exact h₃ B ha hu m (h'.trial hr' (hs.resize r) hK he hδ.2 hd hv hm) j hj m'
    (h'.trial hr' (hs.resize r) hK he hδ.2 hd hv hm')

end RangeExtension

end FoldManifolds
