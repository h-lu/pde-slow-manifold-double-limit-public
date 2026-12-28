module
public import Solution.Plane.Turn
public import Solution.Raw.Sheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full derivative of a lift built from free initial coordinates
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

variable {U : ℝ} {P Q : Col} {α₀ : ℝ}

def missingSlow (n : ℕ) : W →L[ℝ] E :=
  ptSlow ∘L extLI.toContinuousLinearMap ∘L (ContinuousLinearMap.id ℝ W - clipCL n)

theorem missingSlow_apply (n : ℕ) (w : W) : missingSlow n w = pt 0 (ext (w-clip n w)) := rfl

structure FreePlane (p : Data) (n : ℕ) (e τ a : ℝ) (k : Critical) (w : W) (t : ℝ) (P : Col) : Prop where
  time : P (par 1 0) = freeVelocity p n e τ a k w t
  label : ∀ v, P (par 0 v) = freeColumn p n e τ a k w v t + missingSlow n v

theorem meanPath_derive (p : Data) (e t : ℝ) :
    HasDerivAt (meanPath p e) (pt 0 (flat (-e))) t := by
  have hc : HasDerivAt (clock p e) (-e) t := by
    simpa only [mul_one,zero_sub] using!
      (hasDerivAt_const t p.b).sub ((hasDerivAt_id' t).const_mul e)
  exact (ptSlow ∘L flatLI.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hc

theorem free_plane {Z : Chart} (d₀ : LaunchTime p e τ) (h : ForceJets p l K b C M)
    (hg : EntranceData p n k) (hw : w ∈ ballN n (2*p.r)) (hn : 0 < n)
    (ht : t ∈ Ioo τ (last p e)) (hd : DifferentiableAt ℝ Z (par t w))
    (hy : ∀ᶠ s in 𝓝 t, Z (par s w) = bare p n e τ a k w s + meanPath p e s + missingSlow n w)
    (hz : ∀ᶠ v in 𝓝 w, Z (par t v) = bare p n e τ a k v t + meanPath p e t + missingSlow n v) :
    FreePlane p n e τ a k w t (fderiv ℝ Z (par t w)) := by
  constructor
  · obtain ⟨V,_,_,hv⟩ := d₀.limited h hg hw.2 hn hw.1 a
    have hu := (hd.hasFDerivAt.comp_hasDerivAt t (par_hasDerivAt t w)).congr_of_eventuallyEq
      (show (fun s => bare p n e τ a k w s+meanPath p e s+missingSlow n w) =ᶠ[𝓝 t]
        Z ∘ (fun s => par s w) from hy.mono fun _ hh => hh.symm)
    rw [freeVelocity,freeTime,(hv.derive _ ht).deriv]
    exact hu.unique (((hv.derive _ ht).add (meanPath_derive p _ _)).add_const _)
  intro v
  have hi : HasFDerivAt (fun z => par t z) parLabel w := by
    have he : (fun z => par t z) = fun z => par t 0 + parLabel z := by ext1; simp [par_add]
    rw [he]; exact parLabel.hasFDerivAt.const_add _
  have hu := (hd.hasFDerivAt.comp w hi).congr_of_eventuallyEq
    (show (fun z => bare p n e τ a k z t+meanPath p e t+missingSlow n z) =ᶠ[𝓝 w]
      Z ∘ (fun z => par t z) from hz.mono fun _ hh => hh.symm)
  have ha := (((d₀.labels h hg a hw.2 (Ioo_subset_Icc_self ht)).hasFDerivAt).add_const
    (meanPath p e t)).add (missingSlow n).hasFDerivAt
  exact DFunLike.congr_fun (hu.unique ha) v

theorem WaveLaunch.raw_plane (g : WaveLaunch p n l K b C M e 0 T δ A k)
    (ha : A 0 = ai p e) (hw : w ∈ ballN n (2*p.r)) (hn : 0 < n)
    (ht : t ∈ Ioo 0 T) :
    let Q := fderiv ℝ (lift n (bareSheet p n e k)) (par t w)
    Split Q ∧ FreePlane p n e 0 (A 0) k w t Q := by
  have hd := g.toLaunchTime.sheet g.toForceJets g.data g.domain hn
  have ht' := Ioo_subset_Ioo_right g.endTime.2 ht
  have hx : par t w ∈ strip (last p e) (2*p.r) := ⟨Ioo_subset_Icc_self ht',hw.2⟩
  have he (s : ℝ) (hs : s ∈ Ioo 0 (last p e)) (z : W) :
      lift n (bareSheet p n e k) (par s z) =
        bare p n e 0 (A 0) k z s + meanPath p e s + missingSlow n z := by
    rw [lift,bare_base,bare_sheet_value _ _ _ (Ioo_subset_Icc_self hs),ha]; rfl
  exact ⟨hd.split hx,free_plane g.toLaunchTime g.toForceJets g.data hw hn ht' (hd.diff hx)
    ((eventually_mem_set.mpr (Ioo_mem_nhds ht'.1 ht'.2)).mono (fun _ hs => he _ hs _))
      (Eventually.of_forall (he t ht'))⟩

theorem FreePlane.mode (h : FreePlane p n e τ a k w t P) (hj : 0 < j) (hk : keeps n j) :
    P (par 0 (modeLabel j)) = freeColumn p n e τ a k w (modeLabel j) t := by
  rw [h.label,missingSlow_apply,modeLabel_keep hj hk,sub_self,ext_zero,show pt 0 0 = 0 from rfl,add_zero]

theorem FreePlane.partner (h : FreePlane p n e τ (A τ) k w t P) (hk : keeps n m) :
    ∃ v, P v = partnerColumn p n e τ A k m w t := by
  rw [partnerColumn]; split
  · exact ⟨_,h.time⟩
  next hm => exact ⟨_,h.mode (Nat.pos_of_ne_zero hm) hk⟩

end FoldManifolds
