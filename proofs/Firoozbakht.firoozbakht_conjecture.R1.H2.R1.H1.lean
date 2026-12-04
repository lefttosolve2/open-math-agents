import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1

/-!
Proof of `OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1`: deduces the strict
decrease of `Firoozbakht.firoozbakhtSeq` for `50 ≤ n` from the natural-number power
inequality `((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2)` by raising
both sides to the positive real power `1 / ((n + 1) * (n + 2))`.
-/

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  unfold Firoozbakht.firoozbakhtSeq
  have hprime : (Prime : ℕ → Prop) = Nat.Prime := funext fun p => propext Nat.prime_iff.symm
  rw [hprime]
  have hnat : ((n + 1).nth Nat.Prime) ^ (n + 1) < (n.nth Nat.Prime) ^ (n + 2) := h n hn
  have hreal : ((((n + 1).nth Nat.Prime : ℕ) : ℝ) ^ (n + 1)) <
      (((n.nth Nat.Prime : ℕ) : ℝ) ^ (n + 2)) := by
    exact_mod_cast hnat
  set z : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
  have hz : 0 < z := by positivity
  have hrpow := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg _) _) hreal hz
  have hl : ((((n + 1).nth Nat.Prime : ℕ) : ℝ) ^ (n + 1)) ^ z =
      (((n + 1).nth Nat.Prime : ℕ) : ℝ) ^ (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    dsimp only [z]
    push_cast
    field_simp
    ring
  have hr : (((n.nth Nat.Prime : ℕ) : ℝ) ^ (n + 2)) ^ z =
      ((n.nth Nat.Prime : ℕ) : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    dsimp only [z]
    push_cast
    field_simp
  rw [hl, hr] at hrpow
  exact hrpow
