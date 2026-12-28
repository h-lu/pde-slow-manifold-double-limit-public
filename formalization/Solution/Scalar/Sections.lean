module
public import Solution.Scalar.Implicit
public import Solution.Window.Widths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform sufficiency for the scalar section tests
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {b C A : ℝ} {l : ℕ}

/-- Use a smaller closed fast interval than the open domain of the zero curve. -/
theorem sections_of_box (p : Data) (h : ScalarBox p.R b C A l)
    (hd : A/2 ≤ p.d) (hs : EntrySize (A/2) p.b)
    (hρ : p.ρ ∈ Ioo 0 (A/2)) (hm : 5*(C*A) < μ p 1) :
    Sections p := by
  have hA := h.pos
  have hs' : EntrySize A p.b := ⟨hs.pos,by linarith [hs.inside],by linarith [hs.root]⟩
  obtain ⟨hr,_,hp,hq,he⟩ := entry_results p h hs'
  have hu : ub p ∈ rootWindow p := (Classical.epsilon_spec hr.exists).1
  have hu' : |ub p| < A/2 := by
    unfold rootWindow at hu
    rw [abs_lt]
    constructor <;> linarith [hu.1,hu.2,hs.root,Real.sqrt_nonneg p.b]
  have huρ := max_lt hu' hρ.2
  have hC := h.cost_pos
  let rate := (C*A + μ p 1/5)/2
  have hrate : C*A < rate := by unfold rate; linarith
  refine ⟨hs.pos,hρ.1,huρ.trans_le hd,hr,hp,hq,he,A/2,huρ,A,hs'.inside,rate,
    (mul_pos hC hA).trans hrate, by unfold rate; linarith, scalarZero p.R A,?_⟩
  intro a ha
  have ha' : |a| < A := (abs_le.mpr ha).trans_lt (by linarith)
  obtain ⟨hz,_,hiff⟩ := h.scalarZero_spec ha'.le
  refine ⟨hz,(h.scalarZero_smooth ha').of_le (by simp),h.curvature_pos ha',fun v hv => ?_⟩
  have hx : ‖(a,v,(0:ℝ))‖ ≤ A :=
    (box_norm _ _ _ _).mpr ⟨ha'.le,abs_le.mpr hv,by simp [hA.le]⟩
  obtain ⟨hf,hg⟩ := h.smooth hx
  refine ⟨hf,hg,?_,hiff v (abs_le.mpr hv),fun _ => ?_⟩
  · rw [(hasDerivAt_fast_u hf).deriv]
    exact (h.Fu hx).trans_lt hrate
  · rw [(hasDerivAt_fast_v hf).deriv]
    exact (h.Fv hx).2.trans_lt (by norm_num)

theorem BoxSize.shrink {A' : ℝ} (h : BoxSize b C A) (hc : 0 < C)
    (ha : 0 < A') (ha' : A' ≤ A) : BoxSize b C A' := by
  have h₁ := mul_le_mul_of_nonneg_left ha' hc.le
  exact ⟨ha,ha'.trans h.fits,ha'.trans_lt h.small,h₁.trans_lt h.first,
    (mul_le_mul_of_nonneg_left h₁ hc.le).trans_lt h.second⟩

/-- The section width depends only on the finite budget, the cutoff radius
and a positive lower bound for the first nonconstant eigenvalue. -/
theorem uniform_sections {d m : ℝ} (hb : 0 < b) (hc : 0 < C) (hd : 0 < d)
    (hm : 0 < m) :
    ∃ u > 0, ∀ p : Data, ∀ l : ℕ, 3 ≤ l → Admissible p.R → Budget l b C p.R →
      d ≤ p.d → m ≤ μ p 1 → p.b ∈ Ioo 0 u → p.ρ ∈ Ioo 0 u → Sections p := by
  obtain ⟨A₀,h₀⟩ := exists_box_size hb C
  let A := min A₀ (min d (m/(6*C)))
  have hA : 0 < A := lt_min h₀.pos (lt_min hd (by positivity))
  have h₁ : BoxSize b C A := h₀.shrink hc hA (min_le_left _ _)
  have h₂ : A ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : A ≤ m/(6*C) := (min_le_right _ _).trans (min_le_right _ _)
  have h₄ : 5*(C*A) < m := by
    linarith [(le_div_iff₀ (show 0 < 6*C by positivity)).mp h₃]
  obtain ⟨u,hu,hs⟩ := small_entry_size (half_pos hA)
  refine ⟨u,hu,fun p l hl hg hR hd' hm' hb' hρ' => ?_⟩
  exact sections_of_box p ⟨hg,hR,hl,h₁⟩ ((half_le_self hA.le).trans (h₂.trans hd'))
    (hs _ hb') ⟨hρ'.1,(hs _ hρ').inside⟩ (h₄.trans_le hm')

/-- Each admissible germ admits the required two independent small sections
for every fixed positive spectral length and cutoff size. -/
theorem eventual_sections {L d : ℝ} {R : Reaction} (hR : Admissible R)
    (hL : 0 < L) (hd : 0 < d) (h : ℝ) (χ : ℝ → ℝ) (B r : ℝ) :
    ∀ᶠ s in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), Sections ⟨h,L,R,χ,d,s.1,s.2,B,r⟩ := by
  obtain ⟨b,C,hb⟩ := hR.budget 3
  let q₀ : Data := ⟨h,L,R,χ,d,0,0,B,r⟩
  obtain ⟨u,hu,hs⟩ := uniform_sections hb.1 hb.2.1 hd (μ_pos q₀ hL (j := 1) one_pos)
  exact ((nhdsGT_basis _).prod (nhdsGT_basis _)).eventually_iff.mpr
    ⟨(u,u),⟨hu,hu⟩,fun s h' => hs _ _ le_rfl hR hb le_rfl le_rfl h'.1 h'.2⟩

end FoldManifolds

