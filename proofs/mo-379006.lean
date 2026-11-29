import OMAStatements.S_mo_379006
import Mathlib

open OMA.S_mo_379006

namespace OMA.S_mo_379006.Aux

theorem key (Q L D U : Matrix (Fin 3) (Fin 3) ℝ)
    (hL1 : ∀ i, L i i = 1) (hL2 : ∀ i j, i < j → L i j = 0)
    (hU1 : ∀ i, U i i = 1) (hU2 : ∀ i j, j < i → U i j = 0)
    (hD : D 0 2 = 0 ∧ D 2 0 = 0)
    (h : Q = L * D * U) (hdet : Q.det ≠ 0) (h00 : Q 0 0 = 0)
    (h01 : Q 0 1 = 0 ∨ Q 1 0 = 0) : False := by
  have l01 := hL2 0 1 (by decide)
  have l02 := hL2 0 2 (by decide)
  have l12 := hL2 1 2 (by decide)
  have u10 := hU2 1 0 (by decide)
  have u20 := hU2 2 0 (by decide)
  have u21 := hU2 2 1 (by decide)
  have l00 := hL1 0
  have l11 := hL1 1
  have l22 := hL1 2
  have u00 := hU1 0
  have u11 := hU1 1
  have u22 := hU1 2
  obtain ⟨d02, d20⟩ := hD
  have hd : Q.det = D.det := by
    rw [h, Matrix.det_mul, Matrix.det_mul]
    simp [Matrix.det_fin_three, l00, l11, l22, u00, u11, u22, l01, l02, l12, u10, u20, u21]
  have e00 : Q 0 0 = D 0 0 := by
    rw [h]; simp [Matrix.mul_apply, Fin.sum_univ_three, l00, l01, l02, u00, u10, u20, d02, d20]
  have e01 : Q 0 1 = D 0 0 * U 0 1 + D 0 1 := by
    rw [h]; simp [Matrix.mul_apply, Fin.sum_univ_three, l00, l01, l02, u11, u21, d02, d20]
  have e10 : Q 1 0 = L 1 0 * D 0 0 + D 1 0 := by
    rw [h]; simp [Matrix.mul_apply, Fin.sum_univ_three, l00, l11, l12, u00, u10, u20, d02, d20]
  have hD00 : D 0 0 = 0 := by rw [← e00]; exact h00
  rw [hd, Matrix.det_fin_three] at hdet
  apply hdet
  rcases h01 with h01 | h01
  · rw [e01, hD00] at h01
    simp only [zero_mul, zero_add] at h01
    rw [d02, d20, hD00, h01]; ring
  · rw [e10, hD00] at h01
    simp only [mul_zero, zero_add] at h01
    rw [d02, d20, hD00, h01]; ring

theorem conj_entry (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    ((σ.permMatrix ℝ) * A * (σ.permMatrix ℝ).transpose) i j = A (σ i) (σ j) := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp only [Equiv.symm_apply_eq]
  generalize σ j = c
  fin_cases c <;> simp

end OMA.S_mo_379006.Aux

theorem OMA.solution : type_of% @OMA.S_mo_379006.main := by
  have hA : A.det ≠ 0 := by simp [A, Matrix.det_fin_three]
  refine ⟨hA, ?_⟩
  rintro ⟨σ, L, D, U, hL1, hL2, hU1, hU2, hD, h⟩
  have hdet : ((σ.permMatrix ℝ) * A * (σ.permMatrix ℝ).transpose).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permutation]
    have : ((Equiv.Perm.sign σ : ℤˣ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact mul_ne_zero (mul_ne_zero this hA) this
  refine OMA.S_mo_379006.Aux.key _ L D U hL1 hL2 hU1 hU2 ⟨hD.1, hD.2.1⟩ h hdet ?_ ?_
  · rw [OMA.S_mo_379006.Aux.conj_entry]
    generalize σ 0 = a
    fin_cases a <;> simp [A]
  · rw [OMA.S_mo_379006.Aux.conj_entry, OMA.S_mo_379006.Aux.conj_entry]
    have hne : σ 0 ≠ σ 1 := fun e => by simpa using σ.injective e
    generalize σ 0 = a at hne
    generalize σ 1 = b at hne
    fin_cases a <;> fin_cases b <;> simp [A] at hne ⊢
