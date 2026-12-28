module
public import Solution.Budgeted.Tail
public import Solution.Extension.Model
public import Solution.Comparison.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite tests and a common band budget at fixed sections
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j l : ℕ} {e K b C M H N R t τ i δ E₀ : ℝ}
  {Z Y V : Path} {x y u : D} {v w : W} {A : ℝ → ℝ} {k : Critical} {f : Frame} {S : Family}
variable {F : ℕ → D → Path}
variable {B W₀ G : Path} {a A₀ P₀ d s : ℝ}
variable {r : ℕ} {L T : ℝ}
variable {C₀ C₁ η ζ E₁ c U : ℝ} {κ : ℕ → Critical} {ρ : ℝ}

def ChartTests (p : Data) (e η E₀ : ℝ) :=
  ∀ A : ℝ → ℝ, entryRoot p e (A 0) →
    (∀ t ∈ Icc (past p e) 0, HasDerivAt A (p.R.f (A t,clock p e t,e)) t) →
    ∀ n, 0 < n → ∀ m, Trial p n e η A m → ∀ k ≥ n, ∀ m', Trial p k e η A m' →
      PrefixCost p n e E₀ m m'

structure CostBand (p : Data) (l : ℕ) (b C M H C₀ C₁ η e : ℝ) : Prop where
  separation : Separated p C₁ e
  space : 2 * Real.exp (C₀/e) ≤ Real.exp (C₁/e)
  chain : BandChain p l b C M e H (bandSize C₁ e) (2*p.r)
  tests : ChartTests p e η (Real.exp (C₀/e))

theorem CostBand.step (g : CostBand p l b C M H C₀ C₁ η e) (n : ℕ) :
    OneStep p n e (Real.exp (C₁/e)) (8*H) := by
  rw [← bandSize_pow]
  exact g.chain.one n

theorem bandUniform_resize (p : Data) (b C T ρ : ℝ) (l : ℕ) :
    bandUniform {p with r := ρ} l b C T = bandUniform p l b C T ∧
    bandReserve {p with r := ρ} l b C = bandReserve p l b C ∧
    columnUniform {p with r := ρ} l b C M (bandUniform p l b C T) =
      columnUniform p l b C M (bandUniform p l b C T) := by
  unfold bandUniform bandReserve columnUniform strongStep strongConstant slowCharge jacLip forceLip
    cutLip compositionLip
  rw [compositionBound_resize]
  exact ⟨rfl,rfl,rfl⟩

theorem fixed_band_radius (p : Data) (l : ℕ) (b C M H : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), 2*ρ ≤ 1 ∧ 4*columnUniform p l b C M H*(2*ρ) ≤ 1/4 := by
  have ht : Tendsto (fun r : ℝ => 4*columnUniform p l b C M H*(2*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => 4*columnUniform p l b C M H*(2*r)) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/2),
    ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/4))] with ρ hr hg
  exact ⟨by linarith [hr.2],hg⟩

theorem FiniteCosts.bands (hc : FiniteCosts p) (h : ForceJets p l K b C M) :
    ∃ C₁ > 0, ∃ C₀ > 0, ∃ η > 0, ∃ H > 0, ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      ∀ᶠ e in 𝓝[>] (0:ℝ), CostBand {p with r := ρ} l b C M H C₀ C₁ η e := by
  obtain ⟨hB,C₀,h₀,T,hT,η,hη,ζ,hζ,hf⟩ := hc
  obtain ⟨_,hs⟩ := hf.exists
  obtain ⟨C₁,h₁,hg⟩ := Separated.reserve h.order hB
    (C₀ := C₀) (hs.mono fun _ he => he.1) (bandReserve p l b C)
  let H := bandUniform p l b C T
  refine ⟨C₁,h₀.trans h₁,C₀,h₀,η,hη,H,(Real.exp_pos _).trans_le (le_max_left _ _),?_⟩
  filter_upwards [hf,fixed_band_radius p l b C M H] with ρ hr hu
  obtain ⟨h₁',h₂',h₃'⟩ := bandUniform_resize (M := M) p b C T ρ l
  have ha := (h.resize ρ).band_chain h₀ h₁ hζ hB hT hu.1 (by rw [h₁',h₃']; exact hu.2)
  rw [h₁',h₂'] at ha
  filter_upwards [hr,hg,ha] with e he hb h'
  exact ⟨hb.1,(mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans hb.2,
    h' hb.1 hb.2 (fun n hn => ⟨(he.2 n hn).1,(he.2 n hn).2.1⟩),
    fun A ha hu n hn => (he.2 n hn).2.2 A ha hu⟩

end FoldManifolds

