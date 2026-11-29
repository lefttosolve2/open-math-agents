import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3

/-!
# Classify simple odd prime divisors of `1 + q` modulo 12

For a unitary perfect number `n` and an odd prime `q ∥ n`, every odd prime
divisor `p ∥ n` of `1 + q` falls into one of four residue classes modulo 12:
- `p = 3`, which contributes at most `1` to the cardinality;
- `p ≡ 5 (mod 6)` (equivalently `p ≡ 5` or `11 (mod 12)`), for which `3 ∣ 1 + p`,
  so each such prime contributes to the 3-adic valuation of `σ*(n)`;
- `p ≡ 7 (mod 12)`, for which `4 ∣ 1 + p` and `3 ∤ 1 + p`, so each such prime
  contributes at least `2` to the 2-adic valuation of `σ*(n)`;
- `p ≡ 1 (mod 12)`, for which `2 ∥ 1 + p` and `3 ∤ 1 + p`.

Eliminating `p = 3` and bounding each of the three remaining residue classes
uniformly yields the parent local factor bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R1

/-- Local bound on simple prime divisors of `1 + q` congruent to `5 (mod 6)`
(equivalently `3 ∣ 1 + p`). -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ((1 + q).primeFactors.filter (fun p => p % 6 = 5 ∧ n.factorization p = 1)).card ≤ D

/-- Local bound on simple prime divisors of `1 + q` congruent to `7 (mod 12)`
(equivalently `4 ∣ 1 + p` and `3 ∤ 1 + p`). -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ((1 + q).primeFactors.filter (fun p => p % 12 = 7 ∧ n.factorization p = 1)).card ≤ D

/-- Local bound on simple prime divisors of `1 + q` congruent to `1 (mod 12)`
(equivalently `2 ∥ 1 + p` and `3 ∤ 1 + p`). -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ((1 + q).primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)).card ≤ D

/-- Every odd prime is either `3`, congruent to `5 (mod 6)`, congruent to `7 (mod 12)`,
or congruent to `1 (mod 12)`. -/
lemma odd_prime_mod_twelve {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p = 3 ∨ p % 6 = 5 ∨ p % 12 = 7 ∨ p % 12 = 1 := by
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  · right
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    have hndvd3 : ¬ 3 ∣ p := by
      intro hdvd
      rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
      · omega
      · exact hp3 h3.symm
    have hmod3 : p % 3 ≠ 0 := fun h => hndvd3 (Nat.dvd_of_mod_eq_zero h)
    by_cases h5 : p % 6 = 5
    · exact Or.inl h5
    · have h61 : p % 6 = 1 := by omega
      by_cases h7 : p % 12 = 7
      · exact Or.inr (Or.inl h7)
      · exact Or.inr (Or.inr (by omega))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3.H1 := by
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩ ⟨D3, hD3⟩
  refine ⟨1 + D1 + D2 + D3, fun n hn q hq hq2 hq1 => ?_⟩
  let S := (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let S5 := (1 + q).primeFactors.filter (fun p => p % 6 = 5 ∧ n.factorization p = 1)
  let S7 := (1 + q).primeFactors.filter (fun p => p % 12 = 7 ∧ n.factorization p = 1)
  let S1 := (1 + q).primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1)
  have hsub : S ⊆ insert 3 (S5 ∪ S7 ∪ S1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp2, hp1⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    rcases odd_prime_mod_twelve hprime hp2 with rfl | h5 | h7 | h1
    · exact Finset.mem_insert_self 3 _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp_pf, h5, hp1⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp_pf, h7, hp1⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp_pf, h1, hp1⟩))
  have hcard : S.card ≤ 1 + S5.card + S7.card + S1.card := by
    calc
      S.card ≤ (insert 3 (S5 ∪ S7 ∪ S1)).card := Finset.card_le_card hsub
      _ ≤ (S5 ∪ S7 ∪ S1).card + 1 := Finset.card_insert_le _ _
      _ ≤ (S5 ∪ S7).card + S1.card + 1 := by
        have := Finset.card_union_le (S5 ∪ S7) S1
        omega
      _ ≤ S5.card + S7.card + S1.card + 1 := by
        have := Finset.card_union_le S5 S7
        omega
      _ = 1 + S5.card + S7.card + S1.card := by omega
  have h1 : S5.card ≤ D1 := hD1 n hn q hq hq2 hq1
  have h2 : S7.card ≤ D2 := hD2 n hn q hq hq2 hq1
  have h3 : S1.card ≤ D3 := hD3 n hn q hq hq2 hq1
  change S.card ≤ 1 + D1 + D2 + D3
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R1
