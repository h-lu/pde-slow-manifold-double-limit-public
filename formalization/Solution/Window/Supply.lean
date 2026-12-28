module
public import Solution.Window.Trials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sufficiency and rich simultaneous instances for the finite-order windows
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l : ℕ} {e K b C M H N R c C₀ : ℝ} {S : Family}
variable {a W t δ : ℝ} {k : Critical} {A : ℝ → ℝ} {m m' : Frame}

theorem ForceSupply.finite_costs (hv : ForceSupply p l K R) (hR : 400 ≤ R) (hb : 1 ≤ p.B)
    (hs : Sections p) (ha : Admissible p.R) : FiniteCosts p := by
  obtain ⟨b,C,M,h,hB⟩ := hv
  have hc := le_mul_of_one_le_left h.exponent_pos.le (show 1 ≤ R by linarith)
  have hu := h.uniform_steps hb hc hB
  have hM : 0 < 8*strongConstant p (forceLip p l b C) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  obtain ⟨q⟩ := hu.local_plan h.toCutDomain hb hM hs ha
  obtain ⟨δ,hδ,hd⟩ := hs.root_domain h.order h.length h.alg
  obtain ⟨d,Y,_,_,r₀,hr₀,κ,hκ⟩ := hs.singular h.order h.length h.alg ha
  refine ⟨hb,_,h.exponent_pos.trans_le hc,_,hM,δ/2,half_pos hδ,1,zero_lt_one,?_⟩
  filter_upwards [q.analytic h hs le_rfl (mul_le_mul_of_nonneg_right hR h.exponent_pos.le)
    hb hB,hd,Ioc_mem_nhdsGT hr₀] with r hr hr' hr₀'
  obtain ⟨E,hE,hq⟩ := hr
  let a := {p with r := r}
  have hk (n : ℕ) : EntranceData a n (κ n) := (hκ _ hr₀' n).1.data
  have ht := hq κ hk (fun _ _ => ⟨0,0,0⟩) E ⟨hE.1,le_rfl⟩
  filter_upwards [hu,Ioc_mem_nhdsGT hE.1,Ioc_mem_nhdsGT h.entry] with e he he' he''
  refine ⟨he.1,fun n hn => ⟨(he.2 r n).1 1,(he.2 r n).2.2,?_⟩⟩
  intro A hA ho m hm j hj m' hm'
  exact ht.trial he' hr' hk (fun _ hs => q.anchor_smooth h.toCutDomain
    ⟨he'.1,he'.2.trans hE.2⟩ he'' hs) hn hA ho hm hj hm'

theorem available_of_costs (ha : Admissible p.R) (hs : Sections p) (hc : CutRange p)
    (hf : FiniteCosts p) : Available p :=
  ⟨ha,p.R.g,fun _ => 0,contDiff_const,fun _ => (add_zero _).symm,hs,hc,hf⟩

theorem window_supply {h : ℝ} (hh : 1/2 < h) (hK : 1 ≤ K)
    (ha : ∀ a : Data, a.h = h → a.L = Real.pi → AlgebraBound a K) : WindowSupply h K := by
  obtain ⟨j,hj⟩ := exists_nat_gt h
  let l := j+1
  have hl : h ≤ l := hj.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hl' : 3 ≤ l+2 := by unfold l; omega
  let w : Windows := ⟨fun _ _ _ => 1, fun _ _ _ _ => 1, fun _ _ _ _ _ _ => 0⟩
  have hw : Positive w := fun _ _ _ _ _ _ => ⟨zero_lt_one,fun _ _ => zero_lt_one⟩
  obtain ⟨v,hv,hf⟩ := refine_force_windows hh hl hl' hK ha hw 400
  have ht (a : Data) (hh' : a.h = h) (hL : a.L = Real.pi)
      (hR : Admissible a.R) (hf' : Fits a (l+2) v) :
      Sections a ∧ CutRange a ∧ FiniteCosts a ∧ SectionMargins a K := by
    obtain ⟨_,hs,hc,hm,h⟩ := hf a hh' hL hR hf'
    exact ⟨hs,hc,h.finite_costs le_rfl hf'.2.1 hs hR,hm⟩
  refine ⟨l+2,hl',v,hv,fun _ hR => hR.budget _,ht,?_⟩
  obtain ⟨b,ρ,B,U,P₀,hU,hp,hs,h₀,h₂⟩ := simultaneous_fits h (l+2) hv
  have hr (R : Reaction) (hR : R ∈ U) : Admissible (P₀ R).R := by
    rw [(hp R hR).1]; exact hU.1 _ hR
  have hc (R : Reaction) (hR : R ∈ U) :=
    ht _ (hp R hR).2.1 (hp R hR).2.2.1 (hr _ hR) (hs _ hR)
  refine ⟨b,ρ,B,U,P₀,⟨hU,hp,(hc _ h₂).2.2.2,?_⟩,hs,h₀,h₂⟩
  intro R hR
  obtain ⟨ht',h₁,hf',_⟩ := hc _ hR
  exact available_of_costs (hr _ hR) ht' h₁ hf'

end FoldManifolds

