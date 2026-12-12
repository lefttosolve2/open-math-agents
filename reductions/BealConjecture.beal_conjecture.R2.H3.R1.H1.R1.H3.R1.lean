import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1

/-!
Normalize the dyadic term by writing `k = p * t + β`. The inequality
`k > 2 * p` ensures that the resulting base `2 ^ t` is divisible by four.
The zero remainder gives a primitive signed equation of signature `(p,p,2)`.
The positive remainder uses only the even-second-base case of Ivorra's
normalized equation.

Darmon and Merel, Corollary 9.1.
https://www.math.mcgill.ca/darmon/pub/Articles/Research/18.Merel/paper.pdf
Ivorra, Proposition 1.
https://www.impan.pl/shop/en/publication/transaction/download/product/82637
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R1

/-- The primitive signed square equation at the remaining repeated primes. -/
def H1 : Prop :=
  ∀ {p b d u : ℕ}, p.Prime → 17 ≤ p → (31 < p ∨ p % 8 = 1) →
    4 ∣ b → 0 < b → d % 8 = 7 → u % 2 = 1 →
    d.Coprime b → d.Coprime u → b.Coprime u →
    (b : ℤ) ^ p + (-(d : ℤ)) ^ p ≠ (u : ℤ) ^ 2

/-- The normalized coefficient with an odd first base and even second base. -/
def H2 : Prop :=
  ∀ {p β b d u : ℕ}, p.Prime → 7 ≤ p → 0 < β → β < p →
    4 ∣ b → 0 < b → d % 8 = 7 → u % 2 = 1 →
    d.Coprime b → d.Coprime u → b.Coprime u →
    (-(d : ℤ)) ^ p + (2 : ℤ) ^ β * (b : ℤ) ^ p ≠ (u : ℤ) ^ 2

private theorem repeated_prime_lower_bound {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (h : 31 < p ∨ p % 8 = 1) : 17 ≤ p := by
  rcases h with h | h
  · omega
  · by_contra! hlt
    have h9 : p = 9 := by omega
    exact (by decide : ¬Nat.Prime 9) (h9 ▸ hp)

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1.H3 := by
  intro repeated weighted u d p k hu hd8 _ hcd hp hp7 _ _ hcases he
  have huPos : 0 < u := by omega
  have hdp : (2 : ℕ) ^ (2 * p) ≤ d ^ p := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (show 2 ^ 2 ≤ d by norm_num; omega) p
  have hsum : d ^ p < (2 : ℕ) ^ k := by
    have := pow_pos huPos 2
    omega
  have hk : 2 * p < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (hdp.trans_lt hsum)
  let t := k / p
  let β := k % p
  let b := (2 : ℕ) ^ t
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hb4 : 4 ∣ b := pow_dvd_pow 2 ht
  have hbPos : 0 < b := by dsimp [b]; positivity
  have hbd : b.Coprime d := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left t
  have hbu : b.Coprime u := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hu)).pow_left t
  have hsplit : p * t + β = k := Nat.div_add_mod k p
  have hpow : (2 : ℕ) ^ k = 2 ^ β * b ^ p := by
    calc
      _ = 2 ^ (t * p + β) := by rw [Nat.mul_comm t p, hsplit]
      _ = _ := by rw [pow_add, mul_comm]; dsimp [b]; rw [← pow_mul]
  have hcast : (u : ℤ) ^ 2 + (d : ℤ) ^ p = (2 : ℤ) ^ β * (b : ℤ) ^ p := by
    exact_mod_cast he.trans hpow
  have hsigned : (-(d : ℤ)) ^ p + (2 : ℤ) ^ β * (b : ℤ) ^ p = (u : ℤ) ^ 2 := by
    rw [(hp.odd_of_ne_two (by omega)).neg_pow]
    linarith only [hcast]
  by_cases hβ : β = 0
  · have hrange : 31 < p ∨ p % 8 = 1 := (hcases t (by omega)).elim
      (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    exact repeated hp (repeated_prime_lower_bound hp hp7 hrange) hrange hb4 hbPos hd8 hu
      hbd.symm hcd.symm hbu (by simpa [hβ, add_comm] using hsigned)
  · exact weighted hp hp7 (Nat.pos_of_ne_zero hβ) (Nat.mod_lt k hp.pos) hb4 hbPos hd8 hu
      hbd.symm hcd.symm hbu hsigned

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R1
