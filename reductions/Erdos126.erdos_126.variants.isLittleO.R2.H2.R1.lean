import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1

/-- Uniform bound on the number of prime divisors of a short integer.
For a proof, split at √n. The small primes contribute at most √n,
and the product of the large primes divides D. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ D : ℕ, 0 < D → D ≤ 8 ^ (n / (12 * m)) →
      n ^ (m * D.primeFactors.card) ≤ 2 ^ n

/-- Construct sets avoiding opposite residues at primes above t.
An exceptional collection of moduli is allowed if their product fits
within a budget of t bits. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∃ (A : Finset ℕ) (E : ℕ), k * t ≤ A.card ∧ 0 < E ∧ E ≤ 2 ^ t ∧
      ∀ p : ℕ, p.Prime → t < p → ¬ p ∣ E →
        ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b) % p ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H2 := by
  intro bound construct f hf m hm
  obtain ⟨N, hN⟩ := bound m hm
  obtain ⟨M, hM⟩ := construct (2 * (12 * m)) (by positivity)
  refine ⟨max N ((M + 1) * (12 * m)), ?_⟩
  intro n hn
  obtain ⟨hnN, hnM⟩ := max_le_iff.mp hn
  let t := n / (12 * m)
  have hd : 0 < 12 * m := by positivity
  have ht : M + 1 ≤ t := (Nat.le_div_iff_mul_le hd).mpr hnM
  have hn1 : 1 ≤ n := Nat.le_trans (by positivity : 0 < (M + 1) * (12 * m)) hnM
  obtain ⟨B, E, hB, hE, hsize, avoid⟩ := hM t (by omega)
  have hlarge : n ≤ B.card := by
    have hr : n % (12 * m) < 12 * m := Nat.mod_lt n hd
    have heq : n % (12 * m) + 12 * m * t = n := Nat.mod_add_div n (12 * m)
    have hlo : 12 * m * 1 ≤ 12 * m * t := Nat.mul_le_mul_left _ (by omega)
    rw [mul_assoc] at hB
    omega
  obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq hlarge
  let D := primorial t * E
  have hD : 0 < D := Nat.mul_pos (primorial_pos t) hE
  have hbudget : D ≤ 8 ^ t := by
    calc
      D ≤ 4 ^ t * 2 ^ t := Nat.mul_le_mul (primorial_le_four_pow t) hsize
      _ = 8 ^ t := by rw [← mul_pow, show (4 : ℕ) * 2 = 8 by decide]
  have hs : (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    refine hprime.mem_primeFactors ?_ hD.ne'
    by_cases small : p ≤ t
    · exact dvd_mul_of_dvd_left (hprime.dvd_primorial_iff.mpr small) E
    apply dvd_mul_of_dvd_right
    by_contra he
    obtain ⟨⟨a, b⟩, hab, hsum⟩ :=
      (hprime.prime.dvd_finsetProd_iff (fun x : ℕ × ℕ => x.1 + x.2)).mp hdvd
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    exact avoid p hprime (lt_of_not_ge small) he a (hAB ha) b (hAB hb) hne (Nat.mod_eq_zero_of_dvd hsum)
  have hcard : f n ≤ D.primeFactors.card :=
    le_trans ((hf n).1 A hA) (Finset.card_le_card hs)
  exact le_trans (Nat.pow_le_pow_right hn1 (Nat.mul_le_mul_left m hcard))
    (hN n hnN D hD hbudget)

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1
