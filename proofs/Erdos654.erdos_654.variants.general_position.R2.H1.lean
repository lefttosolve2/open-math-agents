import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R2

-- Step Erdos654.erdos_654.variants.general_position.R2.H1: hypothesis H1 of reduction Erdos654.erdos_654.variants.general_position.R2
-- Credit: @eraZnus
-- H1 := (∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →       ∃ x ∈ A, (m + 3) * n < 3 * m * distinctDistancesFrom A x) →     ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →       ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

/-! From `(m + 3) n < 3 m D` we get `D > (m + 3) n / (3m) ≥ (1/3 + 1/(3m)) n`, so `c = 1/(3m)`
works. -/

open Filter Finset EuclideanGeometry Erdos654

theorem OMA.solution :
    OMA.R_Erdos654_erdos_654_variants_general_position_R2.H1 := by
  rintro ⟨m, hm, hev⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (3 * (m : ℝ)), by positivity, hev.mono fun n hn A hA hgp => ?_⟩
  obtain ⟨x, hx, hlt⟩ := hn A hA hgp
  refine ⟨x, hx, ?_⟩
  have h1 : ((m : ℝ) + 3) * n < 3 * m * (distinctDistancesFrom A x : ℝ) := by
    exact_mod_cast hlt
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : (1 / 3 + 1 / (3 * (m : ℝ))) * n * (3 * m) = ((m : ℝ) + 1) * n := by
    first
    | (field_simp; ring)
    | field_simp
  have h2 : (1 / 3 + 1 / (3 * (m : ℝ))) * n * (3 * m) <
      (distinctDistancesFrom A x : ℝ) * (3 * m) := by
    rw [key]
    nlinarith
  exact lt_of_mul_lt_mul_right h2 (by positivity)
