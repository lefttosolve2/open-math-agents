import OMAStatements.S_mo_427994
import Mathlib.Tactic

namespace OMA.P_mo_427994

open OMA.S_mo_427994 MvPolynomial

private lemma pderiv_X_self (i : Fin 2) : pderiv i (X i : MvPolynomial (Fin 2) ℂ) = 1 := by
  simp [pderiv_X]

private lemma pderiv_X_ne {i j : Fin 2} (h : i ≠ j) :
    pderiv i (X j : MvPolynomial (Fin 2) ℂ) = 0 := by
  simp [pderiv_X, Ne.symm h]

private lemma act_x5 : act 1 0 0 (X 0 ^ 5) = (5 : ℂ) • (X 0 ^ 5 : MvPolynomial (Fin 2) ℂ) := by
  simp only [act, Derivation.leibniz_pow, pderiv_X_self,
    pderiv_X_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, Algebra.smul_def,
    map_ofNat, map_one, map_zero]
  ring

private lemma act_x3y2 :
    act 1 0 0 (X 0 ^ 3 * X 1 ^ 2) = (1 : ℂ) • (X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) := by
  simp only [act, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_X_self, pderiv_X_ne (by decide : (0 : Fin 2) ≠ 1),
    pderiv_X_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, Algebra.smul_def,
    map_ofNat, map_one, map_zero]
  ring

lemma main_proof : type_of% @OMA.S_mo_427994.main := by
  refine ⟨⟨rfl, act_x5, act_x3y2⟩, ?_⟩
  intro a b c l h
  have hact : act a b c f =
      (5 * a) • (X 0 ^ 5 : MvPolynomial (Fin 2) ℂ) +
      (2 * b + 5 * c) • (X 0 ^ 4 * X 1) +
      a • (X 0 ^ 3 * X 1 ^ 2) +
      (3 * c) • (X 0 ^ 2 * X 1 ^ 3) := by
    simp only [act, f, map_add, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_ne (by decide : (0 : Fin 2) ≠ 1),
      pderiv_X_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, Algebra.smul_def,
      map_add, map_mul, map_ofNat]
    ring
  have hrel :
      (5 * a) • (X 0 ^ 5 : MvPolynomial (Fin 2) ℂ) +
      (2 * b + 5 * c) • (X 0 ^ 4 * X 1) +
      a • (X 0 ^ 3 * X 1 ^ 2) +
      (3 * c) • (X 0 ^ 2 * X 1 ^ 3) =
      l • (X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2) := by
    rw [← hact, h, f]
  have hev := fun v : Fin 2 → ℂ => congrArg (MvPolynomial.aeval v) hrel
  have e10 : 5 * a = l := by
    have h1 := hev ![1, 0]
    simp only [map_add, map_mul, map_pow, map_smul, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at h1
    linear_combination h1
  have e11 : 6 * a + 2 * b + 8 * c = 2 * l := by
    have h1 := hev ![1, 1]
    simp only [map_add, map_mul, map_pow, map_smul, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at h1
    linear_combination h1
  have e1m1 : 6 * a - 2 * b - 8 * c = 2 * l := by
    have h1 := hev ![1, -1]
    simp only [map_add, map_mul, map_pow, map_smul, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at h1
    linear_combination h1
  have e12 : 9 * a + 4 * b + 34 * c = 5 * l := by
    have h1 := hev ![1, 2]
    simp only [map_add, map_mul, map_pow, map_smul, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at h1
    linear_combination h1
  have ha : a = 0 := by linear_combination (e11 + e1m1 - 4 * e10) / (-8)
  have hl : l = 0 := by linear_combination -e10 + 5 * ha
  have hc : c = 0 := by linear_combination (e12 - (e11 - e1m1) - 9 * ha + 5 * hl) / 18
  have hb : b = 0 := by linear_combination (e11 - 6 * ha - 8 * hc + 2 * hl) / 2
  exact ⟨ha, hb, hc⟩

end OMA.P_mo_427994

theorem OMA.solution : type_of% @OMA.S_mo_427994.main :=
  OMA.P_mo_427994.main_proof
