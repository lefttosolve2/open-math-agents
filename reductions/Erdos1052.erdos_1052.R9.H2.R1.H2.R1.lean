import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1

-- Bound the number of prime-power blocks in a cofactor admitting a small
-- prime completion. The deficit and its divisibility test are eliminated.
def H1 : Prop :=
  ∃ K : ℕ, ∀ m p : ℕ, p.Prime → p ≠ 2 → p.Coprime m →
    p ≤ 4 * padicValNat 2 m →
    (p + 1) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
      2 * m * p → m.primeFactors.card ≤ K

-- For bounded length, the product of the factors (1 + 1 / x) can
-- equal two for only finitely many sorted tuples of positive integers.
-- Bound all entries at once, specializing the entries to prime powers.
def H2 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ m p : ℕ, 0 < m → 0 < p →
    m.primeFactors.card ≤ K →
    (p + 1) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
      2 * m * p → m ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9_H2_R1.H2 := by
  intro hcount hsize
  obtain ⟨K, hK⟩ := hcount
  obtain ⟨B, hB⟩ := hsize K
  refine ⟨B, ?_⟩
  intro m D hD hsum hdvd
  dsimp only
  let p := 2 * m / D - 1
  change p.Prime → p ≠ 2 → p.Coprime m → p ≤ _ → _
  intro hp hodd hcop hsmall
  have hm : 0 < m := by omega
  have hquot : p + 1 = 2 * m / D := by
    dsimp [p] at hp ⊢
    have := hp.two_le
    omega
  have hmul : (p + 1) * D = 2 * m := by
    rw [hquot, Nat.div_mul_cancel hdvd]
  have heq : (p + 1) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) =
      2 * m * p := by
    have h := congrArg ((p + 1) * ·) hsum
    rw [Nat.mul_add, hmul] at h
    nlinarith
  apply le_trans (padicValNat_le_nat_log (p := 2) m)
  exact (Nat.log_le_self 2 m).trans (hB m p hm hp.pos (hK m p hp hodd hcop hsmall heq) heq)

end OMA.R_Erdos1052_erdos_1052_R9_H2_R1_H2_R1
