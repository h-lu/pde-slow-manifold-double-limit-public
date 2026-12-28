module
public import Solution.Transport.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decay estimate and the exact uncoupled heat law on the distinguished row
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false


variable {p : Data} {l n j : ℕ} {t τ a e E₀ M K b C : ℝ} {Z Y : Path}

theorem Mixed.continuous_path (hy : Mixed p n e τ j a Z Y) :
    ContinuousOn Y (stepInterval p e) := by
  obtain ⟨_,_,_,_,_,_,hv,_⟩ := hy
  exact hv.2.1

theorem Mixed.continuous_row (hy : Mixed p n e τ j a Z Y) :
    ContinuousOn (fun s => (Y s).snd j) (stepInterval p e) :=
  (slowRow j).continuous.comp_continuousOn hy.continuous_path

theorem Mixed.exact_heat (hy : Mixed p n e τ j a Z Y) (hg : p.R.g = 0)
    (hτ : τ ∈ stepInterval p e) (ht : t ∈ stepInterval p e) :
    (Y t).snd j = Real.exp (-(e*μ p j*(t-τ)))*a := by
  obtain ⟨h₀,_,F,G,_,_,hv,hf⟩ := hy
  have h : Heat (e*μ p j) (past p e) (last p e) (fun s => (Y s).snd j) (fun _ => 0) := by
    apply heat_of_ode ((slowRow j).continuous.comp_continuousOn hv.2.1) continuousOn_const
    intro s hs
    have h₁ := (hf s (Ioo_subset_Icc_self hs)).2
    have h₂ := (hv.ode hs j).2
    have h₃ : ((G-F) s).snd j = 0 := by
      simp only [Pi.sub_apply,slow_sub,lp.coeFn_sub,Pi.sub_apply,(h₁.1.2 _).2,(h₁.2.2 _).2]
      simp [slow,hg,mode,atField]
    rwa [h₃] at h₂
  simpa only [response,h₀,mul_zero,intervalIntegral.integral_zero,add_zero,neg_mul] using
    h.between continuousOn_const hτ ht

theorem Mixed.row_derivative (hy : Mixed p n e τ j a Z Y)
    (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (ht : t ∈ Ioo (past p e) (last p e)) :
    ∃ d, |d| ≤ e*(cutLip p l b C*‖Y t‖) ∧
      HasDerivAt (fun s => (Y s).snd j) (-(e*μ p j)*(Y t).snd j+d) t := by
  obtain ⟨_,_,F,G,_,_,hv,hf⟩ := hy
  refine ⟨_,?_,(hv.ode ht j).2⟩
  have hu := Ioo_subset_Icc_self ht
  have hb := (h.estimate he hu (s := p.h) ⟨by linarith [h.order],le_rfl⟩ n (Z t + Y t) (Z t)).2
  rw [← (hf t hu).2.2.eq,← (hf t hu).2.1.eq,lower_self,add_sub_cancel_left,obs_self] at hb
  exact (coord_le _ _).trans hb

theorem CutDomain.damped (h : CutDomain p l K b C) (he : e ∈ Ioc 0 p.b)
    (hs : OneStep p n e E₀ M) (hm : cutLip p l b C*M ≤ μ p (J p e)/2)
    (hz : Extended p n e (past p e) (last p e) Z)
    (hj : J p e ≤ j) (hn : keeps n j) (hy : Mixed p n e τ j a Z Y)
    (hτ : τ ∈ Icc 0 (horizon p e)) (ht : t ∈ Icc τ (horizon p e)) :
    |(Y t).snd j| ≤ Real.exp (-(e*μ p j*(t-τ))/2) * |a| := by
  have hI := Icc_subset_Icc_left (b := horizon p e) hτ.1
  have hS : Icc τ (horizon p e) ⊆ stepInterval p e :=
    fun _ hr => observation_mem h.order h.entry he.1 (hI hr)
  have hτ' := hS (left_mem_Icc.mpr hτ.2)
  have hu := hS (right_mem_Icc.mpr hτ.2)
  rw [← show (Y τ).snd j = a from hy.1]
  apply scalar_decay (hy.continuous_row.mono hS) _ ht
  intro s hst
  have hs' := Ioo_subset_Icc_self hst
  obtain ⟨d,hd,he'⟩ := hy.row_derivative h he
    ⟨hτ'.1.trans_lt hst.1,hst.2.trans_le hu.2⟩
  refine ⟨d,hd.trans ?_,he'⟩
  have hv := hs.rescale hz hj hn hy (hI hs') (hS hs')
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (cutLip_nonneg _ _ _ _)) he.1.le).trans ?_
  have hg := mul_le_mul_of_nonneg_left (hm.trans
    (div_le_div_of_nonneg_right (μ_mono p hj) (by norm_num))) he.1.le
  exact (by simpa only [mul_div_assoc',mul_assoc] using
    mul_le_mul_of_nonneg_right hg (abs_nonneg ((Y s).snd j)))


end FoldManifolds

