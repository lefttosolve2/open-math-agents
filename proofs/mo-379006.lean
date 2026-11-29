import OMAStatements.S_mo_379006
import Mathlib

open OMA.S_mo_379006

namespace MO379006

open Matrix

lemma conj_apply (σ : Equiv.Perm (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    ((σ.permMatrix ℝ) * M * (σ.permMatrix ℝ).transpose) i j = M (σ i) (σ j) := by
  rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp [Equiv.Perm.inv_def]

lemma facts (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    A a a = 0 ∧ A b b = 0 ∧ A a b + A a c = 1 ∧ A b a + A b c = 1 ∧ A b a + A c a = 1 ∧
      A a b + A c b = 1 ∧ A a b + A b a = 1 ∧ (A a b = 0 ∨ A a b = 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [A]

theorem solve : A.det ≠ 0 ∧
    ¬ ∃ (σ : Equiv.Perm (Fin 3)) (L D U : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
      (∀ i, U i i = 1) ∧ (∀ i j, j < i → U i j = 0) ∧
      (D 0 2 = 0 ∧ D 2 0 = 0 ∧ ((D 0 1 = 0 ∧ D 1 0 = 0) ∨ (D 1 2 = 0 ∧ D 2 1 = 0))) ∧
      (σ.permMatrix ℝ) * A * (σ.permMatrix ℝ).transpose = L * D * U := by
  refine ⟨by simp [A, Matrix.det_fin_three], ?_⟩
  rintro ⟨σ, L, D, U, hL1, hL0, hU1, hU0, ⟨hD02, hD20, hD⟩, hE⟩
  have e : ∀ i j, A (σ i) (σ j) = (L * D * U) i j := fun i j => by
    rw [← hE]; exact (conj_apply σ A i j).symm
  obtain ⟨f00, f11, r0, r1, c0, c1, s01, b01⟩ :=
    facts (σ 0) (σ 1) (σ 2) (by simp) (by simp) (by simp)
  simp only [e] at f00 f11 r0 r1 c0 c1 s01 b01
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at f00 f11 r0 r1 c0 c1 s01 b01
  have l00 := hL1 0; have l11 := hL1 1; have l22 := hL1 2
  have l01 := hL0 0 1 (by decide); have l02 := hL0 0 2 (by decide); have l12 := hL0 1 2 (by decide)
  have u00 := hU1 0; have u11 := hU1 1; have u22 := hU1 2
  have u10 := hU0 1 0 (by decide); have u20 := hU0 2 0 (by decide); have u21 := hU0 2 1 (by decide)
  simp only [l00, l11, l22, l01, l02, l12, u00, u11, u22, u10, u20, u21, hD02, hD20,
    zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] at f00 f11 r0 r1 c0 c1 s01 b01
  rcases hD with ⟨h01, h10⟩ | ⟨h12, h21⟩
  · simp only [h01, h10, f00, zero_mul, mul_zero, add_zero, zero_add] at r0
    exact absurd r0 (by norm_num)
  · simp only [h12, h21, f00, zero_mul, mul_zero, add_zero, zero_add] at f11 r0 r1 c0 c1 s01 b01
    rcases b01 with h | h
    · -- D 1 0 = 1, D 0 1 = 0
      have hd10 : D 1 0 = 1 := by linarith
      simp only [h, hd10, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at c0 c1 f11
      have hl21 : L 2 1 = 0 := by linarith
      simp only [hl21, zero_mul, mul_zero, add_zero, zero_add] at c1
      linarith
    · have hd10 : D 1 0 = 0 := by linarith
      simp only [h, hd10, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at r0 r1 f11
      have hu12 : U 1 2 = 0 := by linarith
      simp only [hu12, zero_mul, mul_zero, add_zero, zero_add] at r1
      nlinarith

end MO379006

theorem OMA.solution : type_of% @OMA.S_mo_379006.main := MO379006.solve
