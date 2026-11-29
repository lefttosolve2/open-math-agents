import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R2.H2.R1
-- Credit: @josusanmartin
-- If every one of the lowest j base-p digits of m is below p / 2 then m % p ^ j is below p ^ j / 2, so a carry forces a large digit.

lemma oma_low_digits (n p j : ℕ) (h : ∀ r < j, 2 * ((n / p ^ r) % p) < p) :
    2 * (n % p ^ j) + 1 ≤ p ^ j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have h1 := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    have h2 : 2 * ((n / p ^ j) % p) + 1 ≤ p := h j (Nat.lt_succ_self j)
    have h3 := Nat.mul_le_mul_left (p ^ j) h2
    rw [Nat.mod_pow_succ, pow_succ]
    nlinarith [h1, h3]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R2_H2_R1.H1 := by
  intro p m j hc
  by_contra hne
  have hall : ∀ r < j, 2 * ((m / p ^ r) % p) < p := fun r _ => not_le.mp (fun h => hne ⟨r, h⟩)
  have h4 := oma_low_digits m p j hall
  omega
