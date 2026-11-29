import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1_H2_R2_H2_R1

-- Each prime of S occurs at most once in the product of shifts.
-- Choosing a divisor for each endpoint therefore gives an injection.
def H1 : Prop :=
  ∀ (d : ℕ) (S T : Finset ℕ), 0 < d → T ⊆ S →
    (∀ q ∈ S, q.Prime ∧ ¬ q ∣ d) →
    (∏ p ∈ S, (1+p)) ∣ d * ∏ q ∈ S, q →
    (T.filter fun p => ∃ q ∈ S, q ∣ 1+p).card ≤
      (S.filter fun q => q ∣ ∏ p ∈ T, (1+p)).card

-- Common primes in residue class one are the internal divisors
-- that the valuation at three does not control.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Even a → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
      (S.filter fun q => q % 3 = 1 ∧
        q ∣ ∏ p ∈ S.filter (fun p => p % 3 = 1), (1+p)).card ≤ M

-- Apart from three itself, each prime outside residue class one
-- contributes a factor of three through its own shift.
def H3 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), 0 < c → (∀ q ∈ S, q.Prime) →
    (∏ p ∈ S, (1+p)) ∣ (2 * (2^a*c)) * ∏ p ∈ S, p →
    (S.filter fun q => q % 3 ≠ 1).card ≤ c.factorization 3 + 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1_H2_R2.H2 := by
  intro matching common residue c odd powerful
  obtain ⟨M, hm⟩ := common c odd powerful
  refine ⟨M + (c.factorization 3 + 2), ?_⟩
  intro a S even large b u card range primes balance
  let T := S.filter fun p => p % 3 = 1
  let P := ∏ p ∈ T, (1+p)
  have hd : (∏ p ∈ S, (1+p)) ∣ (2*b) * ∏ p ∈ S, p := by
    rw [← balance]
    exact dvd_mul_left _ _
  have hmatch := matching (2*b) S T (by have hc := odd.pos; dsimp [b]; positivity)
    (Finset.filter_subset _ _) (by
      intro q hq
      obtain ⟨prime, nd⟩ := primes q hq
      refine ⟨prime, fun h => ?_⟩
      rcases prime.dvd_mul.mp h with h | h
      · have small := Nat.le_of_dvd (by decide : 0 < 2) h
        have lower := (Finset.mem_Icc.mp (range hq)).1
        omega
      · exact nd h) hd
  have hcommon := hm a S even large card range primes balance
  have hres := residue c a S odd.pos (fun q hq => (primes q hq).1) hd
  let A := S.filter fun q => q % 3 = 1 ∧ q ∣ P
  let B := S.filter fun q => q % 3 ≠ 1
  have cover : (S.filter fun q => q ∣ P) ⊆ A ∪ B := by
    intro q hq
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hq
    by_cases h : q % 3 = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, h⟩)
  have bound := hmatch.trans ((Finset.card_le_card cover).trans
    ((Finset.card_union_le A B).trans (Nat.add_le_add hcommon hres)))
  simpa only [T, Finset.filter_filter] using bound

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H1_R1_H2_R2_H2_R1
