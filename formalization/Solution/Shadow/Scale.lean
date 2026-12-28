module
public import Solution.Shadow.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing the two Lipschitz constants of the mixed response
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n i j : ℕ} {K b C M e t u T a h v α β R L H σ N ι τ d δ r s : ℝ}
  {x y z : E} {X₀ X₁ : X} {w : W} {m : Frame} {S : Family} {Y Z F G : Path}
  {ν : ℕ → ℝ} {f g : ℝ → X}

def shadowRatio (L a : ℝ) := 1-a/L
def shadowFactor (p : Data) (a N : ℝ) := 2*N / gapUnit p a

structure ShadowScale (p : Data) (e a L N α : ℝ) : Prop extends ShadowGap p e a α where
  fast : 10*a ≤ L
  pos : 0 < N
  small : shadowFactor p a N * Real.sqrt e ≤ 1/2

theorem shadow_scale (hL : 0 < p.L) (ha : 0 < a) (hf : 10*a ≤ L) (hN : 0 < N) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ α, ShadowScale p e a L N α := by
  have h₁ : ∀ᶠ e in 𝓝[>] (0:ℝ), e*μ p 1 ≤ a :=
    ((show Continuous (fun e : ℝ => e*μ p 1) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by simpa using ha))).filter_mono
        nhdsWithin_le_nhds
  have h₂ : ∀ᶠ e in 𝓝[>] (0:ℝ), shadowFactor p a N * Real.sqrt e ≤ 1/2 :=
    ((show Continuous (fun e : ℝ => shadowFactor p a N * Real.sqrt e) by fun_prop).continuousAt
      (x := 0) |>.eventually (eventually_le_nhds (by norm_num))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with e he hh he'
  obtain ⟨α,hg⟩ := shadow_gap hL ha he' he
  exact ⟨α,hg,hf,hN,hh⟩

namespace ShadowScale
variable (q : ShadowScale p e a L N α)
include q

theorem upper_pos : 0 < L := by linarith [q.fast,q.scale]
theorem alpha_pos : 0 < α := (half_pos q.scale).trans_le q.low
theorem margin : 0 < L-4*a := by linarith [q.fast,q.scale]
theorem gap_pos : 0 < gapUnit p a * Real.sqrt e :=
  mul_pos q.unit (Real.sqrt_pos.mpr q.entry)

theorem half : 1/2 ≤ shadowRatio L a := by
  rw [shadowRatio,le_sub_comm,div_le_iff₀ q.upper_pos]
  linarith [q.fast,q.scale]

theorem factor : shadowRatio L a ∈ Ico (0:ℝ) 1 :=
  ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans q.half,
    sub_lt_self _ (div_pos q.scale q.upper_pos)⟩

theorem fast_gain (hr : 0 ≤ r) :
    a/L*r + (L-6*a)*r/(L-4*a) ≤ shadowRatio L a*r := by
  rw [mul_div_right_comm,← add_mul,shadowRatio]
  refine mul_le_mul_of_nonneg_right ?_ hr
  have hp := q.upper_pos
  have hm := q.margin
  have hm' : 0 < L-a*4 := by linarith
  field_simp
  nlinarith [sq_nonneg a]

theorem slow_gain (r : ℝ) :
    2 * (N*e*r / (gapUnit p a * Real.sqrt e)) = shadowFactor p a N * Real.sqrt e*r := by
  have hp := q.unit
  have he := q.entry
  unfold shadowFactor
  field_simp
  rw [Real.sq_sqrt he.le]
  ring

end ShadowScale

end FoldManifolds
