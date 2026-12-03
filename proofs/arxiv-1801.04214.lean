import OMAStatements.S_arxiv_1801_04214
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have hm : Squarefree (5 : ℤ) := Prime.squarefree (Int.prime_iff_natAbs_prime.2 (by norm_num))
  have h1 := (h 2 2 5 2 1 Nat.prime_two le_rfl hm).1
  have hu : IsUnit (⟨1 + ((2 : ℕ) : ℤ) ^ 2 * 2, ((2 : ℕ) : ℤ) ^ 2 * 1⟩ : ℤ√5) := by
    have hmul : (⟨1 + ((2 : ℕ) : ℤ) ^ 2 * 2, ((2 : ℕ) : ℤ) ^ 2 * 1⟩ : ℤ√5) * ⟨9, -4⟩ = 1 := by
      ext <;> simp <;> norm_num
    exact IsUnit.of_mul_eq_one _ hmul
  obtain ⟨a, b, hX, -⟩ := h1 hu
  norm_num at hX
  omega
