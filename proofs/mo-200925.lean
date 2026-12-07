import OMAStatements.S_mo_200925

namespace OMA.S_mo_200925

theorem whole : ∀ (n : ℕ) (a : Fin n → Fin n → ℝ), 0 < n →
    (∀ i j, (a i j)^2 = 1) →
    (∑ i : Fin n, ∑ j : Fin n, (a i j / Real.sqrt n)^2) = n := by
  intro n a hn ha
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he (i j : Fin n) : (a i j / Real.sqrt n)^2 = 1 / (n : ℝ) := by
    rw [div_pow, ha, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp [he, nsmul_eq_mul, hnR]

end OMA.S_mo_200925

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := OMA.S_mo_200925.whole
