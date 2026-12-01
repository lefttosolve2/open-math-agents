import OMAReductions.R_oeis_a062730_R1

theorem OMA.solution : OMA.R_oeis_a062730_R1.H1 := by
  intro r i _ hir hAB _ hap
  have e1 : (r.choose (i + 1) : ℤ) * (i + 1) = r.choose i * ((r : ℤ) - i) := by
    rw [← Nat.cast_sub (show i ≤ r by omega)]
    exact_mod_cast Nat.choose_succ_right_eq r i
  have e2 : (r.choose (i + 2) : ℤ) * (i + 2) = r.choose (i + 1) * ((r : ℤ) - i - 1) := by
    rw [show (r : ℤ) - i - 1 = ((r - (i + 1) : ℕ) : ℤ) by
      rw [Nat.cast_sub (show i + 1 ≤ r by omega)]; push_cast; ring]
    exact_mod_cast Nat.choose_succ_right_eq r (i + 1)
  have hH : 2 * (r.choose (i + 1) : ℤ) = r.choose i + r.choose (i + 2) := by exact_mod_cast hap
  have hk : (r.choose (i + 1) : ℤ) * ((r : ℤ) + 2 - ((r : ℤ) - 2 * i - 2) ^ 2) = 0 := by
    linear_combination -((i : ℤ) + 2) * e1 + ((r : ℤ) - i) * e2 + ((r : ℤ) - i) * ((i : ℤ) + 2) * hH
  set d : ℤ := (r : ℤ) - 2 * i - 2
  have hsq : ((r + 2 : ℕ) : ℤ) = ((d.natAbs * d.natAbs : ℕ) : ℤ) := by
    have := (mul_eq_zero.1 hk).resolve_left (Nat.cast_ne_zero.2 (by omega))
    rw [Int.natAbs_mul_self]
    push_cast
    linarith
  exact ⟨d.natAbs, by exact_mod_cast hsq⟩
