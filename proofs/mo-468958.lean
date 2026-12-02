import OMAStatements.S_mo_468958
import Mathlib

open MvPolynomial OMA.S_mo_468958

namespace OMA.X_mo_468958

private abbrev R := ZMod 2
private abbrev P := MvPolynomial (Fin 2) R

private noncomputable def sub (a b : P) : P →ₐ[R] P := bind₁ ![a, b]

private theorem sub_zero (a b : P) : sub a b (X 0) = a := by simp [sub, bind₁_X_right]

private theorem sub_one (a b : P) : sub a b (X 1) = b := by simp [sub, bind₁_X_right]

private theorem power_injective (k : ℕ) (hk : 0 < k) : Function.Injective (sub (X 0) (X 1 ^ k)) := by
  have he : (sub (X 0 ^ k) (X 1)).comp (sub (X 0) (X 1 ^ k)) = expand k := by
    apply algHom_ext
    intro i
    fin_cases i <;> simp [AlgHom.comp_apply, sub_zero, sub_one, expand_X]
  exact Function.Injective.of_comp (f := sub (X 0 ^ k) (X 1))
    (by rw [← AlgHom.coe_comp, he]; exact expand_injective hk)

private theorem add_swap_injective : Function.Injective (sub (X 0 + X 1) (X 0)) := by
  have he : (sub (X 1) (X 0 - X 1)).comp (sub (X 0 + X 1) (X 0)) = AlgHom.id R P := by
    apply algHom_ext
    intro i
    fin_cases i <;> simp [AlgHom.comp_apply, sub_zero, sub_one, AlgHom.id_apply]
  exact Function.Injective.of_comp (f := sub (X 1) (X 0 - X 1))
    (by rw [← AlgHom.coe_comp, he]; exact fun _ _ h => h)

private theorem shear_injective : Function.Injective (sub (X 0 + X 1 ^ 2) (X 1)) := by
  have he : (sub (X 0 - X 1 ^ 2) (X 1)).comp (sub (X 0 + X 1 ^ 2) (X 1)) = AlgHom.id R P := by
    apply algHom_ext
    intro i
    fin_cases i <;> simp [AlgHom.comp_apply, sub_zero, sub_one, AlgHom.id_apply]
  exact Function.Injective.of_comp (f := sub (X 0 - X 1 ^ 2) (X 1))
    (by rw [← AlgHom.coe_comp, he]; exact fun _ _ h => h)

end OMA.X_mo_468958

open OMA.X_mo_468958

theorem OMA.solution : type_of% @OMA.S_mo_468958.main := by
  refine ⟨?_, ?_, ?_⟩
  · change Function.Injective (aeval ![f1, g])
    rw [aeval_eq_bind₁]
    change Function.Injective (sub f1 g)
    have he :
        (sub (X 0) (X 1 ^ 2)).comp ((sub (X 0 + X 1) (X 0)).comp (sub (X 0) (X 1 ^ 2))) =
        sub f1 g := by
      apply algHom_ext
      intro i
      fin_cases i <;> simp [AlgHom.comp_apply, sub_zero, sub_one, f1, g]
    rw [← he, AlgHom.coe_comp, AlgHom.coe_comp]
    have hp := power_injective 2 (by decide)
    exact hp.comp (add_swap_injective.comp hp)
  · change Function.Injective (aeval ![f1, h])
    rw [aeval_eq_bind₁]
    change Function.Injective (sub f1 h)
    have he : (sub (X 0 + X 1 ^ 2) (X 1)).comp (sub (X 0) (X 1 ^ 4)) = sub f1 h := by
      apply algHom_ext
      intro i
      fin_cases i <;> simp [AlgHom.comp_apply, sub_zero, sub_one, f1, h]
    rw [← he, AlgHom.coe_comp]
    exact shear_injective.comp (power_injective 4 (by decide))
  · intro hAI
    let q : P := X 1 - X 0^2
    have hq : q ≠ 0 := by
      intro he
      have hz := congrArg (eval ![(0 : R), 1]) he
      simp [q] at hz
    have hrel : f2 = f1^2 := by
      have h2 : (2 : P) = 0 := CharP.cast_eq_zero P 2
      simp [f2, f1, g, h, add_sq, h2, ← pow_mul]
    apply hq (hAI (show aeval ![f1, f2] q = aeval ![f1, f2] 0 by
      simp [q, hrel]))
