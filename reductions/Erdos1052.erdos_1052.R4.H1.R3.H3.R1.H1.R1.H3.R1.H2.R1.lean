import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1

/-! Count second witnesses by the prime divisors of their shifted halves. -/


namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1_H2_R1

-- Count simple source primes with nonprime shifted half.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun r => n.factorization r = 1 ∧
      ¬ ((r + 1) / 2).Prime)).card ≤ A

-- Bound the number of eligible partners supplied by any single shifted half.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ r ∈ n.primeFactors,
    n.factorization r = 1 →
    (((r + 1) / 2).primeFactors.filter (fun q =>
      q % 3 = 1 ∧ n.factorization (2 * q - 1) = 1)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨D, hD⟩
  refine ⟨A * D, fun n hn => ?_⟩
  let sources := n.primeFactors.filter (fun r => n.factorization r = 1 ∧
    ¬ ((r + 1) / 2).Prime)
  let partners := fun r : ℕ => ((r + 1) / 2).primeFactors.filter (fun q =>
    q % 3 = 1 ∧ n.factorization (2 * q - 1) = 1)
  apply le_trans (Finset.card_le_card (t := sources.biUnion partners) ?_)
  · apply le_trans (Finset.card_biUnion_le)
    calc
      _ ≤ ∑ _r ∈ sources, D := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hrn, he, _⟩ := Finset.mem_filter.mp hr
        exact hD n hn r hrn he
      _ = sources.card * D := by simp
      _ ≤ A * D := Nat.mul_le_mul_right D (hA n hn)
  · intro q hq
    obtain ⟨hqn, hmod, hpartner, r, hr, hne, he, hd⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqn
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hq2 := hqp.two_le
    have hr2 : r ≠ 2 := by
      rintro rfl
      have := Nat.le_of_dvd (by decide : 0 < 2 + 1) hd
      omega
    have hodd := hrp.eq_two_or_odd.resolve_left hr2
    have hh : r + 1 = 2 * ((r + 1) / 2) := by omega
    rw [hh] at hd
    have hdhalf := (hqp.dvd_mul.mp hd).resolve_left (by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
    have hpos : 0 < (r + 1) / 2 := by omega
    have hmem := Nat.mem_primeFactors.mpr ⟨hqp, hdhalf, Nat.ne_of_gt hpos⟩
    have hle := Nat.le_of_dvd hpos hdhalf
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr
      ⟨hr, he, fun hp => hne (by have := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hdhalf; omega)⟩, Finset.mem_filter.mpr ⟨hmem, hmod, hpartner⟩⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H3_R1_H2_R1
