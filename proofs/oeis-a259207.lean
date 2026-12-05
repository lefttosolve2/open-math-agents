import OMAStatements.S_oeis_a259207

namespace OMA.S_oeis_a259207

open PowerSeries

lemma a_period : ∀ n : ℕ, 10 < n → a n = a (n - 10) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
  have h11 : step^[11] 5 = 26 := by decide
  have h1 : step^[1] 5 = 26 := by decide
  simp only [a]
  rw [show m + 11 - 10 = m + 1 by omega, Function.iterate_add_apply, h11,
    Function.iterate_add_apply, h1]

lemma D_eq : ((1 - X) * (1 + X) * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℚ)
    = 1 - X ^ 10 := by ring

theorem main_proof :
    (∀ n : ℕ, 10 < n → a n = a (n - 10)) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) *
        ((1 - X) * (1 + X) * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      5 + 26 * X + 13 * X ^ 2 + 66 * X ^ 3 + 33 * X ^ 4 + 166 * X ^ 5 + 83 * X ^ 6 +
        416 * X ^ 7 + 208 * X ^ 8 + 104 * X ^ 9 + 47 * X ^ 10 := by
  refine ⟨a_period, ?_⟩
  rw [D_eq]
  have lit : ∀ (c : ℕ) [c.AtLeastTwo], (OfNat.ofNat c : PowerSeries ℚ) = C (OfNat.ofNat c) :=
    fun c _ => (map_ofNat C c).symm
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk]
  simp only [lit, map_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
  by_cases hn : 10 < n
  · rw [if_pos (by omega), coeff_mk, a_period n hn]
    have : ∀ k, k ≤ 10 → n ≠ k := fun k hk => by omega
    simp [this, show n ≠ 0 by omega, show n ≠ 1 by omega]
  · interval_cases n <;> simp [a, step, Function.iterate_succ_apply'] <;> norm_num

end OMA.S_oeis_a259207

theorem OMA.solution : type_of% @OMA.S_oeis_a259207.main := OMA.S_oeis_a259207.main_proof
