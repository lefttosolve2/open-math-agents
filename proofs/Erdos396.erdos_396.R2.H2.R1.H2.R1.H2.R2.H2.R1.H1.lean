import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1

/-! Base-p carry in doubling implies some base-p digit d satisfies p <= 2 * d. -/

private lemma mod_mul_eq (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    n % (a * b) = n % a + a * ((n / a) % b) := by
  have h1 : n = a * (n / a) + n % a := (Nat.div_add_mod n a).symm
  have h2 : n / a = b * ((n / a) / b) + (n / a) % b := (Nat.div_add_mod (n / a) b).symm
  have h3 : n = (a * b) * ((n / a) / b) + (n % a + a * ((n / a) % b)) := by
    calc n = a * (b * ((n / a) / b) + (n / a) % b) + n % a := by rw [← h2]; exact h1
      _ = (a * b) * ((n / a) / b) + (n % a + a * ((n / a) % b)) := by ring
  have hlt : n % a + a * ((n / a) % b) < a * b := by
    have hma : n % a < a := Nat.mod_lt n ha
    have hmb : (n / a) % b + 1 ≤ b := Nat.mod_lt (n / a) hb
    have hmul := Nat.mul_le_mul_left a hmb
    linarith
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]


private lemma double_mod_pow_lt_of_small_digits {p : ℕ} (hp : 2 ≤ p) :
    ∀ j n : ℕ, (∀ r : ℕ, 2 * ((n / p ^ r) % p) < p) → 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro n _; simp [Nat.mod_one]
  | succ j ih =>
    intro n hdig
    have h0 : 2 * (n % p) < p := by simpa using hdig 0
    have hqdig : ∀ r : ℕ, 2 * (((n / p) / p ^ r) % p) < p := by
      intro r
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hdig (r + 1)
    have hih := ih (n / p) hqdig
    rw [pow_succ', mod_mul_eq n p (p ^ j) (by omega) (pow_pos (by omega) j)]
    have hle1 : 2 * ((n / p) % p ^ j) + 1 ≤ p ^ j := hih
    have hmul := Nat.mul_le_mul_left p hle1
    linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p n hp ⟨j, _, hcarry⟩
  by_contra hno
  push Not at hno
  obtain ⟨h0, hge⟩ := hno
  have hall : ∀ r : ℕ, 2 * ((n / p ^ r) % p) < p := by
    intro r
    rcases r with _ | r
    · simpa using h0
    · exact hge (r + 1) (by omega)
  have hlt := double_mod_pow_lt_of_small_digits hp.two_le j n hall
  omega
