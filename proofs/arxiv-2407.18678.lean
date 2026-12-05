import OMAStatements.S_arxiv_2407_18678
import Mathlib

private lemma cover (a : ℤ) (ha : 2 ≤ a) (n : ℕ) :
    ∀ r : ℤ, 4*r = (4*a-1)*(8*a-1)^2 + n →
    ∃ t : ℤ, 8*a-1 ≤ t ∧ r < a*t^2 ∧ (4*a-1)*t^2 ≤ 4*r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hr
    by_cases hn : n < 4
    · refine ⟨8*a-1, le_rfl, ?_, by nlinarith⟩
      have hh : (n : ℤ) < 4 := by exact_mod_cast hn
      nlinarith [sq_nonneg (8*a-3)]
    · obtain ⟨t, ht, hu, hl⟩ := ih (n-4) (by omega) (r-1) (by rw [Nat.cast_sub (by omega : 4 ≤ n)]; push_cast; linarith)
      by_cases hh : r < a*t^2
      · exact ⟨t, ht, hh, by linarith⟩
      · have he : r = a*t^2 := by omega
        refine ⟨t+1, by omega, ?_, ?_⟩
        · nlinarith [mul_nonneg (by omega : 0 ≤ t) (by omega : 0 ≤ a)]
        · nlinarith [mul_nonneg (by omega : 0 ≤ t-(8*a-1)) (by omega : 0 ≤ t)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha hr
  obtain ⟨t, ht, hu, hl⟩ := cover a ha (4*r-(4*a-1)*(8*a-1)^2).toNat r (by rw [Int.toNat_of_nonneg (by linarith)]; ring)
  refine ⟨t.toNat, by omega, ?_, ?_⟩ <;> rw [Int.toNat_of_nonneg (by omega)] <;> linarith
