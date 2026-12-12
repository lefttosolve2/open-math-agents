import OMAStatements.S_mse_4402278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4402278.main := by
  intro G _ _ hG hc g
  have hd : orderOf g ∣ 72 := by
    rw [← hG]
    exact orderOf_dvd_card
  have hne : orderOf g ≠ 72 := by
    intro h
    exact hc (isCyclic_of_orderOf_eq_card g (by rw [h, Nat.card_eq_fintype_card, hG]))
  have hmem : orderOf g ∈ Nat.divisors 72 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
  have hdiv : Nat.divisors 72 = {1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 36, 72} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h <;>
    first | exact absurd h hne | (rw [h]; norm_num)
