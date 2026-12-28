module
public import Solution.Attraction.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Confinement by the scalar reaction residual before the fold
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {l n : ℕ} {K b C M e t a v R A V L τ r s u σ α β δ d : ℝ}
  {x y z : E} {F : Scalar} {Y Z G : Path} {B : ℝ → ℝ}
variable {c H T : ℝ} {f g : ℝ → ℝ}
variable {D₀ D₁ N η γ β₀ R₀ : ℝ}

def residual (p : Data) (e : ℝ) (f : ℝ → ℝ) (t : ℝ) := p.R.f (f t,clock p e t,0)

theorem residual_deriv (hf : ContDiffAt ℝ ∞ p.R.f (f t,clock p e t,0)) (hy : HasDerivAt f v t) :
    HasDerivAt (residual p e f)
      (fu p.R (f t,clock p e t,0)*v - e*fv p.R (f t,clock p e t,0)) t := by
  have hd : HasDerivAt (clock p e) (-e) t := by
    simpa using! ((hasDerivAt_id' t).const_mul e).const_sub p.b
  have h := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (f := fun s => (f s,clock p e s,(0:ℝ))) (hy.prodMk (hd.prodMk (hasDerivAt_const t _)))
  rw [show (v,-e,(0:ℝ)) = v • eU - e • eV by simp [eU,eV],map_sub,map_smul,map_smul] at h
  simpa only [fu,fv,smul_eq_mul,mul_comm v] using! h

theorem inward (ha : 0 < a) (hδ : 0 < δ) (hz : |v-f t| ≤ δ/8)
    (hm : |M| ≤ a*δ) (hx : b ≤ -(10*a)) (ht : δ/4 ≤ |f t|) :
    2*f t*(b*v-M) < 0 := by
  have h₀ := mul_pos ha hδ
  rcases le_total 0 (f t) with hh|hh
  · rw [abs_of_nonneg hh] at ht
    have hp : 0 < v := by linarith [(abs_le.mp hz).1]
    apply mul_neg_of_pos_of_neg (by linarith)
    linarith only [(abs_le.mp hm).1,mul_le_mul_of_nonneg_right hx hp.le,
      mul_le_mul_of_nonneg_left (show δ/8 ≤ v by linarith [(abs_le.mp hz).1]) ha.le,h₀]
  · rw [abs_of_nonpos hh] at ht
    have hp : v < 0 := by linarith [(abs_le.mp hz).2]
    apply mul_neg_of_neg_of_pos (by linarith)
    linarith only [(abs_le.mp hm).2,mul_le_mul_of_nonpos_right hx hp.le,
      mul_le_mul_of_nonneg_left (show v ≤ -(δ/8) by linarith [(abs_le.mp hz).2]) ha.le,h₀]

theorem square_barrier (hc : ContinuousOn f (Icc 0 T)) (hδ : 0 < δ) (h₀ : |f 0| < δ/2)
    (hd : ∀ t ∈ Ioo 0 T, δ/4 ≤ |f t| → |f t| ≤ δ →
      ∃ w, HasDerivAt f w t ∧ 2*f t*w < 0) (ht : t ∈ Icc 0 T) : |f t| < δ/2 := by
  have h₁ : f 0 ^ 2 < (δ/2)^2 := sq_lt_sq.mpr (by rwa [abs_of_pos (half_pos hδ)])
  suffices f t ^ 2 < (δ/2)^2 by simpa only [abs_of_pos (half_pos hδ)] using (sq_lt_sq.mp this)
  refine strict_barrier (hc.pow 2) h₁ ?_ t ht
  intro s hs he
  change f s ^ 2 = (δ/2)^2 at he
  have he' : |f s| = δ/2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> rw [h] <;> simp [abs_of_pos (half_pos hδ)]
  have hh : Icc 0 T ∈ 𝓝[<] s := mem_of_superset (Ioc_mem_nhdsLT hs.1)
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
  have h₂ := ((hc s (Ioc_subset_Icc_self hs)).abs.tendsto.mono_left
    (nhdsWithin_le_of_mem hh)).eventually (Ioo_mem_nhds (show δ/4 < |f s| by linarith)
      (show |f s| < δ by linarith))
  filter_upwards [Ioo_mem_nhdsLT hs.1,h₂] with z hz hz'
  obtain ⟨w,hw,hw'⟩ := hd z ⟨hz.1,hz.2.trans_le hs.2⟩ hz'.1.le hz'.2.le
  refine ⟨_,show HasDerivAt (fun z => f z ^ 2) (w*f z+f z*w) z from by
    simpa only [pow_two] using! hw.mul hw,by linarith⟩


namespace AttractionBand
variable (q : AttractionBand p d σ c a L δ N)
include q

theorem slope_control (he : 0 < e) (h : ScalarTrace p e u d η f) (hu : u ≤ testEnd p e)
    (hη : η ≤ c) (hη' : η ≤ δ/8) (hN : e*N ≤ a*δ) (hf : f 0 < 0)
    (h₀ : |residual p e f 0| < δ/2) (ht : t ∈ Icc 0 u) (hv : σ ≤ clock p e t) :
    fu p.R (f t,clock p e t,0) ∈ Icc (-L) (-(10*a)) := by
  have hI : Icc 0 t ⊆ Icc 0 u := Icc_subset_Icc_right ht.2
  have h₁ (s) (hs : s ∈ Icc 0 t) := clock_on_test q.sections.1 he
    ⟨hs.1,hs.2.trans (ht.2.trans hu)⟩
  have h₂ (s) (hs : s ∈ Icc 0 t) : clock p e s ∈ Icc σ p.b :=
    ⟨hv.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hs.2 he.le) p.b),(abs_le.mp (h₁ s hs)).2⟩
  have h₃ (s) (hs : s ∈ Icc 0 t) : f s ∈ Icc (-d) 0 :=
    ⟨(abs_le.mp (h.size s (hI hs))).1,(q.early_negative he h hu hη hf (hI hs) (h₂ _ hs).1).le⟩
  have h₄ (s) (hs : s ∈ Icc 0 t) := q.cont _ _ (h.size s (hI hs)) (h₁ s hs)
  have hc : ContinuousOn (residual p e f) (Icc 0 t) := fun s hs =>
    (h₄ s hs).continuousAt.comp_continuousWithinAt (f := fun s => (f s,clock p e s,(0:ℝ)))
      ((h.cont.mono hI s hs).prodMk (by unfold clock; fun_prop))
  have ht' := right_mem_Icc.mpr ht.1
  refine q.slope _ (h₃ t ht') _ (h₂ t ht') ((square_barrier hc q.radius h₀ ?_ ht').le.trans
    (half_le_self q.radius.le))
  intro s hs hz hz'
  have hs' := Ioo_subset_Icc_self hs
  obtain ⟨v,hw,hw'⟩ := h.ode s ⟨hs.1,hs.2.trans_le ht.2⟩
  refine ⟨_,residual_deriv (h₄ s hs') hw,inward q.stable q.radius (hw'.trans hη') ?_
    (q.slope _ (h₃ _ hs') _ (h₂ _ hs') hz').2 hz⟩
  rw [abs_mul,abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left (q.vertical _ (h₃ _ hs') _ (h₂ _ hs')) he.le).trans hN

end AttractionBand

end FoldManifolds
