import OMAStatements.S_mo_142334
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_142334
namespace Proof_S_mo_142334
variable {A : Type} [CommRing A] [Algebra ℝ A] (α : Tangent A →ₗ[A] A)

private lemma graph (P : A × Tangent A) : P ∈ orth α ↔ P.1 = -α P.2 := by
  change (P.1 + α P.2 = 0) ↔ _
  exact eq_neg_iff_add_eq_zero.symm

private lemma projects : Function.Bijective (anchor α) := by
  constructor
  · intro P Q h
    change P.val.2 = Q.val.2 at h
    apply Subtype.ext
    exact Prod.ext (by rw [(graph α _).mp P.property, (graph α _).mp Q.property, h]) h
  · intro U
    exact ⟨⟨(-α U,U), (graph α _).mpr rfl⟩, rfl⟩

private lemma defect (U V : Tangent A) (f : A) :
    curvature α U V f = (α ⁅U,V⁆ - U (α V) + V (α U)) * f := by
  simp only [curvature, nabla, Derivation.commutator_apply, map_sub, Derivation.leibniz,
    smul_eq_mul]
  ring

private lemma flat : Closed α ↔ ∀ U V f, curvature α U V f = 0 := by
  constructor
  · intro hc U V f
    have he := (graph α _).mp (hc (-α U,U) ((graph α _).mpr rfl)
      (-α V,V) ((graph α _).mpr rfl))
    simp only [bBracket, map_neg] at he
    rw [defect]
    have hz : α ⁅U,V⁆ - U (α V) + V (α U) = 0 := by
      linear_combination he
    rw [hz, zero_mul]
  · intro h P hp Q hq
    have he := h P.2 Q.2 1
    rw [defect, mul_one] at he
    apply (graph α _).mpr
    simp only [bBracket, (graph α _).mp hp, (graph α _).mp hq, map_neg]
    linear_combination he

private lemma gauge (u : Aˣ) (U : Tangent A) (f : A) :
    nabla α U ((u:A)*f) = (u:A)*(U f - crossTerm α u U * f) := by
  simp only [nabla, crossTerm, Derivation.leibniz, smul_eq_mul]
  rw [mul_sub, sub_mul, mul_sub, mul_assoc (↑u⁻¹ : A), Units.mul_inv_cancel_left]
  ring

private lemma product : (∃ u : Aˣ, ∀ U, crossTerm α u U = 0) ↔
    ∃ u : Aˣ, ∀ U, nabla α U (u:A) = 0 := by
  apply exists_congr
  intro u
  apply forall_congr'
  intro U
  have he := gauge α u U 1
  rw [mul_one, Derivation.map_one_eq_zero, zero_sub, mul_one] at he
  rw [he]
  constructor
  · intro hv
    rw [hv, neg_zero, mul_zero]
  · intro hv
    apply neg_eq_zero.mp
    exact (Units.mul_right_inj u).mp (hv.trans (mul_zero (u:A)).symm)

private lemma cyl_cross {σ : ℝ} (hs : σ^2 = 1) (a u : ℝ) :
    cylinder σ (1,0) (a,u) = a + σ*u := by
  simp only [cylinder]
  linear_combination a * hs

private lemma cyl_closed {σ : ℝ} (hs : σ^2 = 1)
    (u a : ℝ → ℝ) (hu : Differentiable ℝ u)
    (ha : ∀ t, cylinder σ (1,0) (a t,u t) = 0) (t : ℝ) :
    deriv a t = -σ * deriv u t := by
  have he : a = fun t => -σ * u t := by
    funext r
    have hz := ha r
    rw [cyl_cross hs] at hz
    linarith
  rw [he]
  exact ((hu t).hasDerivAt.const_mul (-σ)).deriv

private lemma period {σ : ℝ} (hs : σ^2 = 1)
    (u : ℝ → ℝ) (hp : Function.Periodic u 1) (hu : Differentiable ℝ u)
    (hne : ∀ t, u t ≠ 0) (he : ∀ t, deriv u t / u t = cylinder σ (1,0) (0,1)) :
    False := by
  have hd (t : ℝ) : HasDerivAt (fun r => Real.log (u r)) σ t := by
    have hl := (hu t).hasDerivAt.log (hne t)
    rw [he, cyl_cross hs, mul_one, zero_add] at hl
    exact hl
  have hcont : Continuous (fun r => Real.log (u r)) :=
    continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  obtain ⟨t, _, hz⟩ := exists_hasDerivAt_eq_zero (f' := fun _ => σ) zero_lt_one
    hcont.continuousOn (by simpa using congrArg Real.log (hp 0).symm) (fun r _ => hd r)
  change σ = 0 at hz
  rw [hz] at hs
  norm_num at hs

end Proof_S_mo_142334
open Proof_S_mo_142334

theorem OMA.solution : type_of% @OMA.S_mo_142334.main := by
  constructor
  · intro F _ _ α
    refine ⟨projects α, ?_, ?_, ?_, ?_, defect α, flat α, gauge α, product α⟩
    · intro P Q f
      simp only [act, bBracket, map_add, Derivation.leibniz, smul_eq_mul,
        Derivation.commutator_apply]
      ring
    · intro U f
      simp [act, nabla, sub_eq_add_neg]
    · intro U V f g
      constructor <;> simp only [nabla, map_add, Derivation.add_apply] <;> ring
    intro U a f
    constructor
    · simp only [nabla, Derivation.smul_apply, map_smul, smul_eq_mul]
      ring
    · simp only [nabla, Derivation.leibniz, smul_eq_mul]
      ring
  · intro σ hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a,u⟩ hp
      change 0 < (σ*a + u)*(σ*a + u) + u*u
      by_cases hu : u = 0
      · subst u
        have ha : a ≠ 0 := fun he => hp (by rw [he]; rfl)
        have hs0 : σ ≠ 0 := fun he => by rw [he] at hs; norm_num at hs
        simp only [add_zero, mul_zero]
        exact mul_self_pos.mpr (mul_ne_zero hs0 ha)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hu)
    · rw [cyl_cross hs]
      ring
    · intro a b u v hu hv ha hb t
      rw [cyl_cross hs, cyl_closed hs u a hu ha, cyl_closed hs v b hv hb]
      ring
    · rintro ⟨u,hp,hu,hne,he⟩
      exact period hs u hp hu hne he
