import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro a b c r _ _ _ _ _ hab hc heq
  have key : ∀ x < 5, ∀ y < 5, (x = 0 → y ≠ 0) → (x ^ 4 % 5 + y ^ 4 % 5) % 5 ∉ [0, 3, 4] := by decide +kernel
  have := key _ (a.mod_lt (by norm_num)) _ (b.mod_lt (by norm_num)) fun h h' => by
    simpa [hab.gcd_eq_one] using Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero h')
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.add_mod, heq] at this
  simp at this
  omega
