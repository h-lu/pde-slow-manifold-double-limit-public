module
public import Solution.LeastGain.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low terminal rows cannot detect all starting labels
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

variable {r₀ l₀ H₀ H₁ a₀ b₀ : ℝ} {i I J' : ℕ}

def firstRows (i j : ℕ) : E →ₗ[ℝ] (Fin i → ℝ) × (Fin j → ℝ) where
  toFun x := (fun k => x.fst k.val,fun k => x.snd k.val)
  map_add' x y := by
    apply Prod.ext <;> ext k <;> simp
  map_smul' a x := by
    apply Prod.ext <;> ext k <;> simp

def rowTest (P : Col) (i j : ℕ) : D →ₗ[ℝ] ℝ × (Fin i → ℝ) × (Fin j → ℝ) :=
  timeCL.toLinearMap.prod ((firstRows i j).comp P.toLinearMap)

theorem final_direction (P : Col) (hi : 1+i+j < J p e) :
    ∃ u : W, low p e u = u ∧ 0 < ‖u‖ ∧ FinalRows i j (P (par 0 u)) := by
  let T := (rowTest P i j).comp (finiteDirection (J p e))
  have hn : ¬Function.Injective T := by
    intro ht
    have hm := LinearMap.finrank_le_finrank_of_injective ht
    simp only [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod,Module.finrank_self] at hm
    omega
  have hh : ∃ z, z ≠ 0 ∧ T z = 0 := by
    by_contra! h
    exact hn fun a b hab => sub_eq_zero.mp (by
      by_contra h'
      exact h _ h' (by rw [map_sub,hab,sub_self]))
  obtain ⟨x,hx,ht⟩ := hh
  let u := (finiteDirection (J p e) x).snd
  have hu : finiteDirection (J p e) x = par 0 u := par_ext (show (finiteDirection (J p e) x).fst = 0 from congrArg Prod.fst ht) rfl
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr fun h => hx
    (finite_direction_injective _ (by rw [hu,h,map_zero]; rfl))
  have hw : firstRows i j (P (par 0 u)) = 0 := by
    rw [← hu]
    exact congrArg Prod.snd ht
  refine ⟨u,finite_direction_fixed x,hp,fun k hk => ?_,fun k hk => ?_⟩
  · exact congrFun (congrArg Prod.fst hw) ⟨k,hk⟩
  exact congrFun (congrArg Prod.snd hw) ⟨k,hk⟩

end FoldManifolds

