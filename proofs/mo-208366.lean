import OMAStatements.S_mo_208366
import Mathlib

namespace Aux208366
open OMA.S_mo_208366
open Matrix Polynomial LaurentPolynomial
open scoped MatrixGroups

noncomputable def J : SL(2, Polynomial ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

noncomputable def D : SL(2, LaurentPolynomial ℂ) := ⟨!![T (-1), 0; 0, T 1], by
  rw [Matrix.det_fin_two_of, ← T_add]; simp⟩

theorem evalA_apply (u : (LaurentSeries ℂ)ˣ) (A : SL(2, LaurentPolynomial ℂ)) (i j : Fin 2) :
    (evalA u A : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)) i j =
      LaurentPolynomial.eval₂ HahnSeries.C u ((A : Matrix (Fin 2) (Fin 2) _) i j) := rfl

theorem evalP_apply (u : (LaurentSeries ℂ)ˣ) (A : SL(2, Polynomial ℂ)) (i j : Fin 2) :
    (evalP u A : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)) i j =
      Polynomial.eval₂ HahnSeries.C (u : LaurentSeries ℂ) ((A : Matrix (Fin 2) (Fin 2) _) i j) := rfl

theorem coeD : (D : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) = !![T (-1), 0; 0, T 1] := rfl
theorem coeJ : (J : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) = !![0, 1; -1, 0] := rfl

theorem compatDJ : compatible D J J := by
    unfold compatible
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [evalA_apply, evalP_apply, coeD, coeJ, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_transpose,
        SpecialLinearGroup.coe_inv, adjugate_fin_two, SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, eval₂_T] <;> ring

theorem part1 : (∃ (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)),
      compatible A B C ∧
      evalP t⁻¹ B * ((evalP ((-t)⁻¹) B)⁻¹).transpose ≠ 1 ∧
      ((evalP (-t) C)⁻¹).transpose * evalP t C ≠ 1) := by
  refine ⟨D, J, J, compatDJ, ?_, ?_⟩
  · intro h
    have := congrArg (fun M : SL(2, LaurentSeries ℂ) => (M : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)) 0 0) h
    simp [evalP_apply, coeJ, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_transpose,
        SpecialLinearGroup.coe_inv, adjugate_fin_two, SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] at this
    have h2 := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) this
    norm_num at h2
  · intro h
    have := congrArg (fun M : SL(2, LaurentSeries ℂ) => (M : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)) 0 0) h
    simp [evalP_apply, coeJ, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_transpose,
        SpecialLinearGroup.coe_inv, adjugate_fin_two, SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] at this
    have h2 := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) this
    norm_num at h2

theorem tinv : ((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = HahnSeries.single (-1) 1 := by
  apply Units.inv_eq_of_mul_eq_one_left
  simp [t, HahnSeries.single_mul_single]

theorem part3 : (∃ (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)),
      compatible A B C ∧
      ∀ k : ℤ, (Matrix.of fun i j => (((evalA t A)⁻¹) i j).coeff k).det = 0) := by
  refine ⟨D, J, J, compatDJ, ?_⟩
  · intro k
    rw [Matrix.det_fin_two]
    simp [evalA_apply, coeD, SpecialLinearGroup.coe_inv, adjugate_fin_two, eval₂_T, tinv, t,
      HahnSeries.coeff_single]
    omega

noncomputable def An (n : ℤ) : SL(2, LaurentPolynomial ℂ) := ⟨!![1, T n; 0, 1], by
  rw [Matrix.det_fin_two_of]; simp⟩

noncomputable def Bn (n : ℕ) : SL(2, Polynomial ℂ) :=
  ⟨!![1 + (-1) ^ n * X ^ (2 * n), X ^ n; (-1) ^ n * X ^ n, 1], by
  rw [Matrix.det_fin_two_of]; ring⟩

noncomputable def Cn (n : ℕ) : SL(2, Polynomial ℂ) :=
  ⟨!![1, X ^ n; (-1) ^ n * X ^ n, (-1) ^ n * X ^ (2 * n) + 1], by
  rw [Matrix.det_fin_two_of]; ring⟩

theorem coeAn (n : ℤ) : (An n : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) = !![1, T n; 0, 1] := rfl
theorem coeBn (n : ℕ) : (Bn n : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) =
  !![1 + (-1) ^ n * X ^ (2 * n), X ^ n; (-1) ^ n * X ^ n, 1] := rfl
theorem coeCn (n : ℕ) : (Cn n : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) =
  !![1, X ^ n; (-1) ^ n * X ^ n, (-1) ^ n * X ^ (2 * n) + 1] := rfl

theorem tne : ((t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) ≠ 0 := t.ne_zero

theorem compatB (n : ℕ) : compatible (An (-(n : ℤ))) (Bn n) 1 := by
  unfold compatible
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have ht := tne
  fin_cases i <;> fin_cases j <;>
    simp [evalA_apply, evalP_apply, coeAn, coeBn, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_transpose,
      SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, _root_.zpow_neg, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one] <;> field_simp <;>
    ring_nf <;>
    (try simp only [show ((-1 : LaurentSeries ℂ))^(n*2) = 1 by rw [pow_mul']; norm_num]) <;> ring

theorem compatC (n : ℕ) : compatible (An (n : ℤ)) 1 (Cn n) := by
  unfold compatible
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have ht := tne
  fin_cases i <;> fin_cases j <;>
    simp [evalA_apply, evalP_apply, coeAn, coeCn, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_transpose,
      SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, _root_.zpow_neg, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one] <;> field_simp <;> ring

theorem part2 : (∀ n : ℕ,
      (∃ (A : SL(2, LaurentPolynomial ℂ)) (B : SL(2, Polynomial ℂ)),
        compatible A B 1 ∧ (B 0 1).natDegree = n ∧
        ((evalA t A)⁻¹) 0 1 = -((↑(t⁻¹) : LaurentSeries ℂ) ^ n)) ∧
      (∃ (A : SL(2, LaurentPolynomial ℂ)) (C : SL(2, Polynomial ℂ)),
        compatible A 1 C ∧ (C 0 1).natDegree = n)) := by
  intro n
  refine ⟨⟨An (-(n : ℤ)), Bn n, compatB n, ?_, ?_⟩, ⟨An n, Cn n, compatC n, ?_⟩⟩
  · simp [coeBn]
  · simp [evalA_apply, coeAn, SpecialLinearGroup.coe_inv, adjugate_fin_two, eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, _root_.zpow_neg, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one]
  · simp [coeCn]

end Aux208366

open Aux208366 in
theorem OMA.solution : type_of% @OMA.S_mo_208366.main := ⟨part1, part2, part3⟩
