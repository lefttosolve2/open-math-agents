import OMAStatements.S_oeis_a267887

/-!
# A267887: the rows of Rule 237, read in base 10

From row 2 on, every cell is ON (and every cell outside the row is ON). Row `n + 1` is
therefore row `n` followed by two ON cells, so `a (n + 3) = 100 * a (n + 2) + 11`.
-/

namespace OMA.S_oeis_a267887

lemma eca_iff : ∀ l c r : Bool, eca 237 l c r = true ↔
    c = true ∨ (l = true ↔ r = true) := by decide

lemma state_iff (t : ℕ) : ∀ i : ℤ, state (t + 2) i = true := by
  have r1 : ∀ i : ℤ, state 1 i = true ↔ ¬(i = -1 ∨ i = 1) := fun i => by
    simp only [state, eca_iff, decide_eq_true_eq]; omega
  induction t with
  | zero => intro i; show state 2 i = true; rw [state, eca_iff, r1, r1, r1]; omega
  | succ t ih => intro i; rw [state, ih, ih, ih]; rfl

lemma a_step (n : ℕ) : a (n + 3) = 100 * a (n + 2) + 11 := by
  have row (t : ℕ) : a (t + 2) = ∑ i ∈ Finset.range (2 * (t + 2) + 1), 10 ^ i := by
    simpa only [a, state_iff, if_true, Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun i => (10 : ℕ) ^ i) (2 * (t + 2) + 1)
  rw [row (n + 1), row n, show 2 * (n + 1 + 2) + 1 = 2 + (2 * (n + 2) + 1) by omega,
    Finset.sum_range_add]
  simp only [pow_add, ← Finset.mul_sum]
  rw [show (∑ i ∈ Finset.range 2, (10 : ℕ) ^ i) = 11 by decide]
  omega

end OMA.S_oeis_a267887

open OMA.S_oeis_a267887 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267887.main := by
  have P : ∀ n, 3 < n → (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have := a_step (m + 1)
    have := a_step m
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceSubDiff] at *
    omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℤ⟦X⟧, B * ((1 - X) * (1 - 100 * X)) =
      B - C 101 * (B * X ^ 1) + C 100 * (B * X ^ 2) := fun B => by simp only [map_ofNat]; ring
  rw [e, show (1 - 91 * X + 10201 * X ^ 2 - 10100 * X ^ 3 : ℤ⟦X⟧) =
    1 - C 91 * X ^ 1 + C 10201 * X ^ 2 - C 10100 * X ^ 3 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide +kernel
  · split_ifs <;> first | omega | linarith [P n (by omega)]
