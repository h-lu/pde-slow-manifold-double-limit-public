module
public import Solution.Observed.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform lower bound for every width sequence
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n m j i l : ℕ} {e t s τ u K b C M δ a R : ℝ} {Y Z F G V V' : Path}
  {x y : E} {w v : W} {A : ℝ → ℝ} {k k' : Critical} {f f' : Frame}
variable {α β γ ξ σ T r c d D₀ H L δ₀ δ₁ h₀ h₁ θ B : ℝ}
  {φ ψ χ U₁ Z₁ U₂ Z₂ φ' ψ' : ℝ → ℝ} {z : X} {R₁ : Scalar}
variable {W₀ : WaveMatrix}
variable {v₀ v₁ : BoxPoint} {f₀ : Scalar}
variable {N D₁ D₂ D₃ H₀ H₁ Δ ε η : ℝ} {w₀ w₁ : W} {x₀ x₁ : E}
variable {ι : Type} {f₁ : Filter ι} {ν : ι → ℕ} {ε₁ X₁ X₂ X₃ : ι → ℝ}
  {U : ℝ} {P Q : Col} {α₀ : ℝ}
variable {S : Family} {E₀ T₀ : ℝ} {d₁ : D}
variable {c₀ : ℕ → ℝ}
variable {q : PreparedModel p} {z₀ : Corridor q} {j₀ : PathBounds z₀} {B₀ R₀ : ℝ}

theorem ObservedFamily.turn (h : ObservedFamily p S a r s e)
    (hR : WaveReserve p l K b C M e (past p e) t T δ₀ A)
    (d₀ : CubicForces p l K b C M D₀ H) (hd : RootStability p δ N)
    (hg : ∀ n, EntranceData p n (S.crit n)) (hA : 1024*σ ≤ a*μ p 1)
    (g : TurnControl p l b C M N D₀ H L B e σ (J p e-1) U η ε)
    (hu : U = sizeCap σ (J p e-1)) (hs : s ≤ U)
    (hr : ε ≤ r) (hw : ε ≤ p.r/4) (h₀ : ε ≤ δ₀) (h₁ : turnLoss U η ≤ 1)
    (hθ : ε+(turnLoss U η+3*(4*e^9)) < θ)
    (hR' : ε ≤ R) (hc : Widths c₀)
    (hh : ∀ i, Neighbors i (J p e-1) → Real.exp (-σ*(i:ℝ)^2) ≤ c₀ i)
    (hn : n ∈ Ioo 0 (J p e)) (ha : α ∈ Icc 0 p.ρ) :
    ∃ w ∈ boxInputs p R c₀ e, turns (columns n ((hitFamily S).m e n) w α)
      (columns pde ((hitFamily S).m e pde) w α) θ := by
  have hl (m : ℕ) : WaveLaunch p m l K b C M e (past p e) T δ A (S.crit m) :=
    ⟨hR.toWaveWindow,hd.toRootDomain,hg m⟩
  obtain ⟨_,hm⟩ := h.hom
  have ht := (h.start pde).end_le h.origin hm (hl pde) hR
  obtain ⟨u,hv⟩ := h.levels α ha
  have hu' := hv.reference.2.trans ht
  have hx : a ≤ e*(u-past p e) := hv.age.trans
    (mul_le_mul_of_nonneg_left (by linarith [hR.start.2]) g.rate.1.le)
  have hj := g.sample (hA.trans (mul_le_mul_of_nonneg_right hx (μ_nonneg _ _)))
  have hz := hR.room 0 ⟨hR.start.2,hR.time.le.trans (by linarith [hR.later,hR.gap])⟩
  have hh' : LevelTest p l b C M N D₀ H L B e σ (J p e-1) U η ε u T A :=
    ⟨hj,Nat.sub_add_cancel (J_pos p e),⟨hv.reference.1,by linarith [hR.later,hR.gap]⟩,
      (add_le_add hu' h₀).trans hR.later,hw,by linarith [abs_nonneg (A 0)],
      fun _ hy => (add_le_add_right h₀ _).trans (hR.room _ hy),h₁⟩
  exact hh'.observed_realize h hv (hR.initial hm).symm hr hs d₀ hd hl hu hR' hc hh hθ hn

set_option maxHeartbeats 600000 in
theorem observed_turn (g : ForceJets p l K b C M) (hr : Admissible p.R)
    (hB : 1 ≤ p.B) (hd : RootStability p δ N) (hg : ∀ n, EntranceData p n (S.crit n))
    (ha : 0 < a) (hr' : 0 < r)
    (hf : ∀ᶠ e in 𝓝[>] (0:ℝ), ObservedFamily p S a r s e)
    (hR : 0 < R) (hc : Widths c₀) :
    LowTurn p (hitFamily S) (boxInputs p R c₀) := by
  obtain ⟨D₀,H,d₀⟩ := g.cubic
  obtain ⟨δ₀,hδ,hg'⟩ := g.reserve hd.sections hr
  let σ := a*μ p 1/1024
  have hσ : 0 < σ := div_pos (mul_pos ha (μ_pos p g.length Nat.one_pos)) (by norm_num)
  have hJ := entry_frequency hB
  intro θ hθ
  let ε := min (min 1 (θ/4)) (min (min R r) (min (p.r/4) δ₀))
  have hε : 0 < ε := lt_min (lt_min one_pos (by positivity))
    (lt_min (lt_min hR hr') (lt_min (by linarith [hd.radius]) hδ))
  have hε' := le_min_iff.mp (le_refl ε)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε'.1
  obtain ⟨⟨h₃,h₄⟩,h₅,h₆⟩ := (and_congr le_min_iff le_min_iff).mp (le_min_iff.mp hε'.2)
  obtain ⟨L,B,hu⟩ := hJ.prepare g hd.sections N D₀ H hσ ⟨hε,h₁⟩
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), 3*(4*e^9) < θ/4 := by
    have hi : ContinuousAt (fun x : ℝ => 3*(4*x^9)) 0 := by fun_prop
    exact (hi.eventually (gt_mem_nhds (by simpa using (by positivity : 0 < θ/4)))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hf,hg',hu,(hJ.scalar s).bound hσ,hJ.large.eventually (hc.lower hσ),
    (hJ.turn_loss hσ).eventually (eventually_lt_nhds hε),ht] with e he he' h h₀ hh hl ht' n hn α hα
  have hp := past_short g.order hB (show 0 < e from h.rate.1)
  obtain ⟨A,t,T,hv⟩ := he' (past p e) ⟨le_rfl,hp.2⟩ hp.1
  exact he.turn hv d₀ hd hg (by unfold σ; linarith) h rfl h₀ h₄ h₅ h₆ (hl.le.trans h₁)
    (by linarith only [h₂,hl,ht',hθ]) h₃ hc hh hn hα


end FoldManifolds

