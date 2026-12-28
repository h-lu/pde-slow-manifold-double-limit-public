module
public import Solution.Selection.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ordered local choices through the complete prefix construction
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {K b C C₀ h L : ℝ} {l : ℕ} {R : Reaction} {χ : ℝ → ℝ}

theorem mixedExponent_rank (p : Data) (B : ℝ) (l : ℕ) (b C : ℝ) :
    mixedExponent {p with B := B} l b C = mixedExponent p l b C := by
  unfold mixedExponent stepExponent forceLip cutLip compositionLip compositionBound
  rw [compCost_congr (u := p) (show ({p with B := B} : Data).L = p.L from rfl)]
  rfl

theorem CutDomain.large_exponent (h : CutDomain p l K b C) (hsec : Sections p)
    (hr : Admissible p.R) (hC : mixedExponent p l b C ≤ C₀) :
    ∀ᶠ B in atTop, 1 ≤ B ∧ Nonempty (ChartPlan {p with B := B} C₀) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((10*C₀+1)/deltaH p)] with B hB hb
  let a := {p with B := B}
  have ha : CutDomain a l K b C := ⟨h.order,h.length,h.alg,h.jets,h.budget,h.cutoff,h.scale,
    h.entry,h.margin⟩
  have hh : mixedExponent a l b C ≤ C₀ := (mixedExponent_rank p B l b C).trans_le hC
  exact ⟨hB,(ha.uniform_steps hB hh hb).local_plan ha hB
    (mul_pos (by norm_num) (Real.exp_pos _)) hsec hr⟩

theorem local_domains (hh : 1/2 < h) (hL : 0 < L) (hR : Admissible R) (hχ : Cutoff χ) :
    ∃ l K b C, ∀ᶠ D in 𝓝[>] (0:ℝ), 0 < D ∧
      ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
        CutDomain ⟨h,L,R,χ,D,s.1,s.2,0,0⟩ l K b C := by
  let a : Data := ⟨h,L,R,χ,0,0,0,0,0⟩
  let K := algebraConstant a
  have ha := algebraBound a hh hL
  have hk : 0 < K := zero_lt_one.trans_le ha.1
  obtain ⟨l,hl⟩ := exists_nat_gt h
  obtain ⟨b,C,hb⟩ := hR.budget (l+1)
  have hp := hb.1
  let δ := b / (4*K)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨l,K,b,C,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with D hD
  refine ⟨hD.1,((nhdsGT_basis _).prod (nhdsGT_basis _)).eventually_iff.mpr
    ⟨(δ,δ),⟨hδ,hδ⟩,fun s hs => ?_⟩⟩
  have ht : 0 < 4*K := by positivity
  exact ⟨hh,hL,ha,hl.le,hb,hχ,hD.1,hs.1.1,show K*(2*s.1+2*D) < b by
    linarith [(lt_div_iff₀ ht).mp hs.1.2,(lt_div_iff₀ ht).mp hD.2]⟩

theorem local_construction (hh : 1/2 < h) (hL : 0 < L) (hR : Admissible R) (hχ : Cutoff χ) :
    ∀ᶠ D in 𝓝[>] (0:ℝ), ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)),
      let a : Data := ⟨h,L,R,χ,D,s.1,s.2,0,0⟩
      ∃ l K b C, CutDomain a l K b C ∧ Sections a ∧
      ∃ d, ∃ k : ℕ → Critical, ∀ C₀ ≥ mixedExponent a l b C,
        ∀ᶠ B in atTop, 1 ≤ B ∧ ∃ q : ChartPlan {a with B := B} C₀,
          ∀ᶠ r in 𝓝[>] (0:ℝ), let p := {a with B := B, r := r}
            (∀ n, Singular p n d (k n)) ∧
            ∀ e ∈ Ioc 0 q.E, Homogeneous p e q.c (past p e) (q.endA e) (q.A e) ∧
              ∀ n, BuiltChart p n e (Real.exp (C₀/e)) q.M (k n) (q.A e)
                (chartFrame p n e (q.A e) (k n)) := by
  obtain ⟨l,K,b,C,hn⟩ := local_domains hh hL hR hχ
  filter_upwards [hn] with D hD
  filter_upwards [local_core hh hL hR χ hD.1,hD.2] with s hs h
  obtain ⟨hsec,d,k,hk⟩ := hs
  refine ⟨l,K,b,C,h,hsec 0 0,d,k,fun C₀ hC => ?_⟩
  filter_upwards [h.large_exponent (hsec 0 0) hR hC] with B hb
  obtain ⟨hB,⟨q⟩⟩ := hb
  refine ⟨hB,q,?_⟩
  filter_upwards [hk] with r hr
  exact ⟨hr.1 B,fun e he => ⟨(q.anchor e he).prepared,fun n =>
    q.charts e he r n _ (hr.1 B n).1.data⟩⟩


end FoldManifolds

