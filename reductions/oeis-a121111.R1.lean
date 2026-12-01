import OMAStatements.S_oeis_a121111

-- Reduction oeis-a121111.R1 of A121111: Trajectory of 277777788888899 under "x -> product of digits of x" map.
-- Credit: @tryhardereveryday

/-!
# Smooth-image reduction of the multiplicative persistence conjecture

After one step every number is a digit product, hence `0` or `2^a 3^b 5^c 7^d` (proved below,
`dp_smooth`). If both `2` and `5` divide it, it is a positive multiple of `10`, its last digit is `0`
and the next step gives `0` (`dp_ten_mul`): that branch dies, and is proved here. What can persist is
exactly one of two families, which are the hypotheses:

* `H1`: the `5`-free branch `2^a 3^b 7^d` (every known record lies here: `dp 277777788888899 =
  2^19 3^4 7^6`);
* `H2`: the odd branch containing `5`, `3^b 5^c 7^d` with `c ≥ 1`.

Each asks for persistence at most `10` from the smooth number, i.e. at most `11` from `n`.
This is the reduction used by every computer search on the problem (only `7`-smooth numbers matter).
-/

namespace OMA.R_oeis_a121111_R1

open OMA.S_oeis_a121111

/-- The `5`-free branch: `2^a 3^b 7^d` reaches a single digit within `10` steps. -/
def H1 : Prop :=
  ∀ a b d : ℕ, dp^[10] (2 ^ a * 3 ^ b * 7 ^ d) < 10

/-- The odd branch containing `5`: `3^b 5^c 7^d` with `c ≥ 1` reaches a single digit within `10`
steps. -/
def H2 : Prop :=
  ∀ b c d : ℕ, 1 ≤ c → dp^[10] (3 ^ b * 5 ^ c * 7 ^ d) < 10

lemma smooth_mul {x y : ℕ} (hx : ∃ a b c d : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (hy : ∃ a b c d : ℕ, y = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) : ∃ a b c d : ℕ, x * y = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨a', b', c', d', rfl⟩ := hy
  exact ⟨a + a', b + b', c + c', d + d', by ring⟩

lemma smooth_digit {x : ℕ} (h1 : 1 ≤ x) (h9 : x < 10) : ∃ a b c d : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  interval_cases x
  · exact ⟨0, 0, 0, 0, by norm_num⟩
  · exact ⟨1, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 1, 0, 0, by norm_num⟩
  · exact ⟨2, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 0, 1, 0, by norm_num⟩
  · exact ⟨1, 1, 0, 0, by norm_num⟩
  · exact ⟨0, 0, 0, 1, by norm_num⟩
  · exact ⟨3, 0, 0, 0, by norm_num⟩
  · exact ⟨0, 2, 0, 0, by norm_num⟩

/-- A product of a list of digits is `0` or `7`-smooth. -/
lemma prod_digits_smooth : ∀ l : List ℕ, (∀ x ∈ l, x < 10) → l.prod = 0 ∨ ∃ a b c d : ℕ, l.prod = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d
  | [], _ => Or.inr ⟨0, 0, 0, 0, by simp⟩
  | x :: t, h => by
    rw [List.prod_cons]
    rcases Nat.eq_zero_or_pos x with hx | hx
    · left; rw [hx, zero_mul]
    rcases prod_digits_smooth t (fun y hy => h y (List.mem_cons_of_mem _ hy)) with ht | ht
    · left; rw [ht, mul_zero]
    · right; exact smooth_mul (smooth_digit hx (h x List.mem_cons_self)) ht

lemma dp_smooth (n : ℕ) : dp n = 0 ∨ ∃ a b c d : ℕ, dp n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d :=
  prod_digits_smooth _ (fun _ hx => Nat.digits_lt_base (by norm_num) hx)

lemma dp_lt_ten {x : ℕ} (hx : x < 10) : dp x < 10 := by
  interval_cases x <;> decide

lemma iterate_lt_ten (k : ℕ) {x : ℕ} (hx : x < 10) : dp^[k] x < 10 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (dp_lt_ten hx)

/-- A positive multiple of `10` has last digit `0`, so its digit product is `0`. -/
lemma dp_ten_mul {m : ℕ} (hm : 0 < m) (h10 : 10 ∣ m) : dp m = 0 := by
  unfold dp
  rw [Nat.digits_def' (by norm_num) hm, List.prod_cons, Nat.mod_eq_zero_of_dvd h10, zero_mul]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121111.main := by
  intro h1 h2 n
  rw [Function.iterate_succ_apply]
  rcases dp_smooth n with h0 | ⟨a, b, c, d, hm⟩
  · rw [h0]; exact iterate_lt_ten 10 (by norm_num)
  rw [hm]
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simpa using h1 a b d
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    simpa using h2 b c d hc
  -- both 2 and 5 divide: a positive multiple of 10 dies in one step
  have hpos : 0 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by positivity
  have h10 : 10 ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h5c : 5 ∣ 5 ^ c := dvd_pow_self 5 (by omega)
    have : 2 * 5 ∣ 2 ^ a * 5 ^ c := Nat.mul_dvd_mul h2a h5c
    exact (show (10 : ℕ) = 2 * 5 by norm_num) ▸ this.trans ⟨3 ^ b * 7 ^ d, by ring⟩
  rw [Function.iterate_succ_apply, dp_ten_mul hpos h10]
  exact iterate_lt_ten 9 (by norm_num)

end OMA.R_oeis_a121111_R1
