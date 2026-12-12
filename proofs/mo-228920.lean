import OMAStatements.S_mo_228920
import Mathlib

-- Proof of mo-228920
-- Credit: @shingokmg
-- Method: det (g⁻¹ F(g)) = conj (det g) / det g has absolute value 1, while the scalar matrix 2·1
-- has determinant 2^n with |2^n| ≠ 1 for n ≥ 1.

namespace OMA.P_mo_228920

open OMA.S_mo_228920

theorem norm_det_langMap (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ‖((langMap n g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det‖ = 1 := by
  have hd : ((g : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
    exact this.ne_zero
  simp only [langMap, Units.val_mul, Matrix.det_mul, Matrix.coe_units_inv,
    Matrix.GeneralLinearGroup.map, Units.coe_map]
  have e : ((starRingEnd ℂ).mapMatrix (g : Matrix (Fin n) (Fin n) ℂ)).det =
      starRingEnd ℂ (g : Matrix (Fin n) (Fin n) ℂ).det := (RingHom.map_det _ _).symm
  erw [e]
  rw [Matrix.det_nonsing_inv, norm_mul, Complex.norm_conj, Ring.inverse_eq_inv', norm_inv]
  field_simp [norm_ne_zero_iff.2 hd]

theorem main_aux : ∀ n : ℕ, 1 ≤ n → ¬ Function.Surjective (langMap n) := by
  intro n hn hsurj
  let h : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    ⟨(2 : ℂ) • 1, (1 / 2 : ℂ) • 1, by simp [smul_smul], by simp [smul_smul]⟩
  obtain ⟨g, hg⟩ := hsurj h
  have h1 := norm_det_langMap n g
  rw [hg] at h1
  simp only [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow] at h1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2] at h1
  have : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  linarith

end OMA.P_mo_228920

theorem OMA.solution : type_of% @OMA.S_mo_228920.main := OMA.P_mo_228920.main_aux
