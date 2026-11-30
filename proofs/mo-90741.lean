import OMAStatements.S_mo_90741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_90741.main := by
  have tp2 (n : ℕ) : ∀ i j : ℕ, i ≤ j →
      Nat.stirlingSecond n i * Nat.stirlingSecond n (j + 1) ≤ Nat.stirlingSecond n (i + 1) * Nat.stirlingSecond n j := by
    induction n with
    | zero => intro _ _ _; simp
    | succ n ih =>
      intro i j hij
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (show i' ≤ j' by omega) with rfl | hlt
        · exact (Nat.mul_comm _ _).le
        · have h1 := ih i' j' hlt.le; have h2 := ih (i' + 1) (j' + 1) (by omega)
          have h3 := ih i' (j' + 1) (by omega); have h4 := ih (i' + 1) j' (by omega)
          simp only [Nat.stirlingSecond_succ_succ]
          zify at h1 h2 h3 h4 hlt ⊢
          nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ j' + 1 + 1) (sub_nonneg.2 h3),
            mul_nonneg (by positivity : (0 : ℤ) ≤ (i' + 1) * (j' + 1 + 1)) (sub_nonneg.2 h2),
            mul_nonneg (by positivity : (0 : ℤ) ≤ i' + 1 + 1) (sub_nonneg.2 h4),
            mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ j' - i') (by positivity : (0 : ℤ) ≤ Nat.stirlingSecond n (i' + 1 + 1)))
              (by positivity : (0 : ℤ) ≤ Nat.stirlingSecond n (j' + 1)), h1]
  intro n k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simpa [sq] using tp2 n k' (k' + 1) (by omega)
