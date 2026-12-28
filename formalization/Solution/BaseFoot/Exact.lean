module
public import Solution.TurnGain.Comparison
public import Solution.PacketBand.Return
public import Solution.HitSlip.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The physical input of a low starting path recovers its label exactly
-/

@[expose] public section
noncomputable section
namespace FoldManifolds
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Classical
set_option autoImplicit false

variable {p : Data} {n j l m d k : ℕ} {b C K e t s D₀ D₁ D₂ a c r δ τ H B L M : ℝ}
  {x y z : X} {v w : E} {Y F Z : Path} {f : Scalar} {A : ℝ → ℝ} {g : Frame}
  {κ κ' : Critical} {u u' : W} {S : Family}
variable {U V W₀ : ℝ → ℝ}
variable {N N₀ D₃ D₄ D₅ D₆ E₀ α β : ℝ} {v₀ v₁ v₂ w₀ w₁ : W}
  {g' : Frame} {P₀ P₁ : Col} {G : Path} {F₀ F₁ : W → E}
variable {ν : ℕ → ℝ} {f₀ g₀ : ℝ → X} {R₀ : ℝ} {V₀ : Path} {D₀' : ℝ}
variable {k₀ : Critical} {f' : Frame} {y₀ : D}
variable {P Q P' Q' : Col} {v₃ v₄ : D} {c₀ c₁ c₂ T R O η β₀ : ℝ}

variable {u₀ u₁ : W} {σ χ γ r₀ r₁ : ℝ}

theorem LaunchBase.zentry (h : LaunchBase p e a g u) (hf : ForceJets p l K b C M) :
    zEntry g u = baseInput g u := by
  obtain ⟨A,κ,hc⟩ := h.charts
  have ht : 0 ≤ horizon p e :=
    div_nonneg (mul_nonneg (by norm_num) hf.entry.le) (mul_nonneg zero_le_two h.box.he.1.le)
  have hy := hc.active_value hf h.box.he h.wide (left_mem_Icc.mpr ht)
  rw [h.fixed] at hy
  have hz := hc.1.bare hf h.box.he h.wide h.fixed ⟨(past_bounds p h.box.hh e).2.le,h.zero⟩
  rw [zEntry,hy,WithLp.add_snd,meanPath,pt_snd,← tailCL_apply,map_add,
    tailCL_apply,tail_flat,zero_add,tailCL_apply]
  rw [baseInput,initialSlow,sPart,hz]
  rfl

theorem PassageFamily.low_entry (h : PassageFamily p K S) (he : e ∈ Ioc 0 S.ε₀)
    (hf : ForceJets p l K b C M) (h₀ : LaunchBase p e a (S.m e pde) u) :
    foot p S e pde (baseInput (S.m e pde) u) = u := by
  obtain ⟨_,_,_,_,hg⟩ := h.local_graph
  rw [foot,entranceAt,clip_pde,← h₀.zentry hf,((hg e he pde).2.2.2.2.2.1 _ h₀.mem).1,h₀.fixed]

end FoldManifolds

