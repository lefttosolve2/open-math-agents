import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2_H1_R1

-- The doubling identity requires substantial reciprocal mass in the simple primes.
def H1 : Prop :=
  ∀ a c : ℕ, 5 ≤ a → Odd c →
    (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      3 / 5 < ∑ p ∈ S, 1 / (p : ℚ)

-- A prime in the denominator can support only one successor.
def H2 : Prop :=
  ∀ b : ℕ, 0 < b → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ b) →
    (∏ p ∈ S, (1 + p)) ∣ b * ∏ p ∈ S, p →
    (∑ p ∈ S.filter (fun p => ∃ q ∈ S, q ∣ 1 + p), 1 / (p : ℚ)) ≤
      5 / 9 * ∑ p ∈ S, 1 / (p : ℚ)

-- With no predecessor, the odd part of p+1 must come from c.
def H3 : Prop :=
  ∀ a c : ℕ, Odd c →
    (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p) →
    (∏ p ∈ S, (1 + p)) ∣ 2 * (2 ^ a * c) * ∏ p ∈ S, p →
    (∑ p ∈ S.filter (fun p => ¬ ∃ q ∈ S, q ∣ 1 + p), 1 / (p : ℚ)) ≤ 1 / 4

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2.H1 := by
  intro hab hchain hroot a c ha hc _ hm S hs he
  by_contra hthree
  have htwo : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hlarge (p) (hp : p ∈ S) : 5 ≤ p := by
    have h := hs p hp
    have hn := h.1.two_le
    have hn2 : p ≠ 2 := by rintro rfl; exact h.2 htwo
    have hn3 : p ≠ 3 := by rintro rfl; exact hthree hp
    have hn4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) h.1
    omega
  have hd := he ▸ dvd_mul_left (∏ p ∈ S, (1 + p)) (∏ p ∈ (2 ^ a * c).primeFactors,
    (1 + p ^ (2 ^ a * c).factorization p))
  have hpos := hc.pos
  have hupper := hchain (2 * (2 ^ a * c)) (by positivity) S (by
    intro p hp
    refine ⟨(hs p hp).1, hlarge p hp, ?_⟩
    intro h
    rcases (hs p hp).1.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hlarge p hp
      omega
    · exact (hs p hp).2 h) hd
  have hr := hroot a c hc hm S (fun p hp => ⟨(hs p hp).1, hlarge p hp⟩) hd
  have hl := hab a c ha hc hm S hs he
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun p => ∃ q ∈ S, q ∣ 1 + p) (fun p => 1 / (p : ℚ))
  linarith

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2_H1_R1
