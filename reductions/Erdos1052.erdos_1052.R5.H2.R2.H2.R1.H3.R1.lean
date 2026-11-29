import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H3_R1

-- Removing a complete prime power preserves the other blocks and gives
-- an exact equation for the deficit of the remaining unitary divisor sum.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ∣ n → q ≠ 2 →
    let m := n / q ^ n.factorization q
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    padicValNat 2 m = padicValNat 2 n ∧
      (∀ p ∈ n.primeFactors, p ≠ q →
        p ∈ m.primeFactors ∧ m.factorization p = n.factorization p) ∧
      (¬ q ∣ m) ∧ 0 < 2 * m - s ∧ (2 * m - s) * q ^ n.factorization q = s

-- For a deficient cofactor, the quotient by its deficit determines the
-- candidate missing block. Bound square prime powers in this inverse problem
-- when their base divides two distinct local sums.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m : ℕ, A < padicValNat 2 m →
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    ∀ q k : ℕ, q.Prime → (¬ q ∣ m) → 0 < k → 0 < 2 * m - s →
      (2 * m - s) * q ^ (k + k) = s →
      ∀ p ∈ m.primeFactors, ∀ r ∈ m.primeFactors, p ≠ r →
        q ∣ Nat.gcd (1 + p ^ m.factorization p) (1 + r ^ m.factorization r) →
        q ≤ 2 * padicValNat 2 m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1.H3 := by
  rintro h ⟨A, hA⟩
  refine ⟨A, ?_⟩
  rintro n hn ha q hq hd ⟨k, hk⟩ ⟨p, hp, r, hr, hpr, dp, dr⟩
  by_cases htwo : q = 2
  · omega
  have he : 0 < n.factorization q :=
    hq.factorization_pos_of_dvd hn.2.ne' hd
  have hself : ¬ q ∣ 1 + q ^ n.factorization q := by
    intro bad
    exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q he.ne')).mp bad)
  obtain ⟨hv, hb, hcop, hpos, heq⟩ := h n q hn hq hd htwo
  obtain ⟨hp', ep⟩ := hb p hp (by rintro rfl; exact hself dp)
  obtain ⟨hr', er⟩ := hb r hr (by rintro rfl; exact hself dr)
  rw [← hv]
  apply hA _ (hv.symm ▸ ha) q k hq hcop (by omega) hpos (hk ▸ heq) p hp' r hr' hpr
  rw [ep, er]
  exact Nat.dvd_gcd dp dr

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1_H3_R1
