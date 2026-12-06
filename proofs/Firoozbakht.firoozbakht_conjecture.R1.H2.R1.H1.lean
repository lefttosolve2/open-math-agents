import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1

theorem rpow_inv_pow (x : ℝ) (hx : 0 ≤ x) (m k : ℕ) :
    (x ^ (1 / ((m : ℝ) + 1))) ^ ((m + 1) * k) = x ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast x k]
  congr 1
  push_cast
  field_simp

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hh := h n hn
  unfold Firoozbakht.firoozbakhtSeq
  have hPr : (_root_.Prime : ℕ → Prop) = Nat.Prime := by
    funext p; exact propext Nat.prime_iff.symm
  rw [hPr]
  have hp : (0 : ℝ) ≤ ((n.nth Nat.Prime : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (((n + 1).nth Nat.Prime : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : ((((n + 1).nth Nat.Prime : ℕ) : ℝ) ^ (1 / (((n + 1 : ℕ) : ℝ) + 1))) ^ ((n + 1) * (n + 2))
      = (((n + 1).nth Nat.Prime : ℕ) : ℝ) ^ (n + 1) := by
    rw [show (n + 1) * (n + 2) = ((n + 1) + 1) * (n + 1) by ring]
    exact rpow_inv_pow _ hq (n + 1) (n + 1)
  have e2 : (((n.nth Nat.Prime : ℕ) : ℝ) ^ (1 / ((n : ℝ) + 1))) ^ ((n + 1) * (n + 2))
      = ((n.nth Nat.Prime : ℕ) : ℝ) ^ (n + 2) := rpow_inv_pow _ hp n (n + 2)
  have hK : (n + 1) * (n + 2) ≠ 0 := by positivity
  rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg hq _) (Real.rpow_nonneg hp _) hK]
  push_cast at e1 ⊢
  rw [e1, e2]
  exact_mod_cast hh
