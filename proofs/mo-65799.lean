import OMAStatements.S_mo_65799
import Mathlib

open OMA.S_mo_65799

theorem OMA.solution : type_of% @OMA.S_mo_65799.main := by
  refine ⟨fun m n p => by ring, fun m n p q => by ring, by norm_num, ?_⟩
  rintro ⟨m, n, p, h, hm⟩
  have hm6 : m ∈ Finset.Icc (-6 : ℤ) 6 := by
    rw [Finset.mem_Icc]; constructor <;> nlinarith [sq_nonneg n, sq_nonneg p, sq_nonneg (m + 6), sq_nonneg (m - 6)]
  have hn6 : n ∈ Finset.Icc (-6 : ℤ) 6 := by
    rw [Finset.mem_Icc]; constructor <;> nlinarith [sq_nonneg m, sq_nonneg p, sq_nonneg (n + 6), sq_nonneg (n - 6)]
  have hp6 : p ∈ Finset.Icc (-6 : ℤ) 6 := by
    rw [Finset.mem_Icc]; constructor <;> nlinarith [sq_nonneg m, sq_nonneg n, sq_nonneg (p + 6), sq_nonneg (p - 6)]
  have key : ∀ m ∈ Finset.Icc (-6 : ℤ) 6, ∀ n ∈ Finset.Icc (-6 : ℤ) 6, ∀ p ∈ Finset.Icc (-6 : ℤ) 6,
      p ^ 2 + (m ^ 2 + n ^ 2) = 37 →
        ({|2 * m * p|, |2 * n * p|, |p ^ 2 - (m ^ 2 + n ^ 2)|} : Multiset ℤ) ≠ {3, 8, 36} := by
    decide +kernel
  exact key m hm6 n hn6 p hp6 h hm
