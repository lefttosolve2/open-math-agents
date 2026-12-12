import OMAStatements.S_mse_2148523

/-!
# Reduction mse-2148523.R1: fewer factors than `n`; the case of two factors

If `a (a + 1) ⋯ (a + k - 1) = n!` with `a > n` and `k ≥ 2`, then `k < n`; this is proved in `main`:
for `n = 0` the product is at least `a + 1 ≥ 2 > 0!`, and for `n ≥ 1`, `n ≤ k` would give
`n! < aⁿ ≤ aᵏ ≤ a (a + 1) ⋯ (a + k - 1)`. What is left is the statement for `2 ≤ k < n`, split into the
Brocard-type case of two factors, `n! = a (a + 1)`, and the case of at least three factors:

* `H1`: `k = 2`: `a (a + 1) = n!` with `2 < n < a` forces `n = 6` (conjecturally it has no solution at all);
* `H2`: `3 ≤ k < n`.
-/

namespace OMA.R_mse_2148523_R1

/-- Two factors: `a (a + 1) = n!` with `2 < n < a` forces `n = 6`. -/
def H1 : Prop := ∀ n a : ℕ, 2 < n → n < a → a * (a + 1) = n.factorial → n = 6

/-- At least three, and fewer than `n`, consecutive factors larger than `n`. -/
def H2 : Prop :=
  ∀ n a k : ℕ, 3 ≤ k → k < n → n < a → ∏ i ∈ Finset.range k, (a + i) = n.factorial → n = 6

theorem factorial_lt_pow {a : ℕ} : ∀ n, 1 ≤ n → n < a → n.factorial < a ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro h; simpa using h
  | succ m hm ih =>
    intro h
    have ih' := ih (by omega)
    rw [Nat.factorial_succ, pow_succ]
    calc (m + 1) * m.factorial < (m + 1) * a ^ m := Nat.mul_lt_mul_of_pos_left ih' (by omega)
      _ ≤ a * a ^ m := Nat.mul_le_mul_right _ (by omega)
      _ = a ^ m * a := by ring

theorem main : H1 → H2 → type_of% @OMA.S_mse_2148523.main := by
  intro h1 h2 n a k han hk he
  have hkn : k < n := by
    by_contra hle
    push_neg at hle
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [Finset.prod_range_succ, Nat.factorial_zero] at he
      have := Nat.eq_one_of_mul_eq_one_left he
      omega
    · have hpow : a ^ k ≤ ∏ i ∈ Finset.range k, (a + i) := by
        have := Finset.pow_card_le_prod (Finset.range k) (fun i => a + i) a
          (fun i _ => Nat.le_add_right a i)
        simpa using this
      have h3 : a ^ n ≤ a ^ k := Nat.pow_le_pow_right (by omega) hle
      have h4 := factorial_lt_pow n hpos han
      omega
  rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | h3
  · have e : ∏ i ∈ Finset.range 2, (a + i) = a * (a + 1) := by
      simp [Finset.prod_range_succ]
    rw [e] at he
    exact h1 n a hkn han he
  · exact h2 n a k h3 hkn han he

end OMA.R_mse_2148523_R1
