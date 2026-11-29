import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R1.H2.R1.H2
-- Credit: @athenasgarden
-- Split: partition the counted primes p by their witness r in S. Since
-- p divides r + 1 and p < ordCompl[2] (r + 1), the odd part of r + 1 has a
-- prime divisor other than p, or its only prime divisor is p itself. The
-- three cases are genuinely different counting problems: a second prime
-- divisor inside S means r branches inside the supplier forest (H1); a
-- second prime divisor among the prime factors of c is charged to the
-- factorization ledger of c, whose exponents the premises control (H2);
-- and the residual case, where no second prime divisor lies in S or in c
-- (including the pure p-power case), is the isolated core (H3). Every
-- counted p falls in at least one class, so the three bounds add.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        ∃ q, q ∈ S ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1))).card ≤ M1

def H2 : Prop :=
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        ∃ q, q ∈ c.primeFactors ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1))).card ≤ M2

def H3 : Prop :=
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M3 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        (∀ q, q.Prime → q ∣ ordCompl[2] (r + 1) → q ≠ p →
          q ∉ S ∧ q ∉ c.primeFactors))).card ≤ M3

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 c hcodd hcfac hccard hc225
  obtain ⟨M1, hM1⟩ := h1 c hcodd hcfac hccard hc225
  obtain ⟨M2, hM2⟩ := h2 c hcodd hcfac hccard hc225
  obtain ⟨M3, hM3⟩ := h3 c hcodd hcfac hccard hc225
  refine ⟨M1 + M2 + M3, fun a S => ?_⟩
  intro h5 hcard hsub hprime heq hsum
  have x1 := hM1 a S h5 hcard hsub hprime heq hsum
  have x2 := hM2 a S h5 hcard hsub hprime heq hsum
  have x3 := hM3 a S h5 hcard hsub hprime heq hsum
  have hcover : S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1)) ⊆
      S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        ∃ q, q ∈ S ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1)) ∪
        (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        ∃ q, q ∈ c.primeFactors ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1)) ∪
          S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        (∀ q, q.Prime → q ∣ ordCompl[2] (r + 1) → q ≠ p →
          q ∉ S ∧ q ∉ c.primeFactors))) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpS, r, hrS, h6, hdvd, hlt⟩ := hp
    by_cases hS : ∃ q, q ∈ S ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hpS, r, hrS, h6, hdvd, hlt, hS⟩))
    · by_cases hC : ∃ q, q ∈ c.primeFactors ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨hpS, r, hrS, h6, hdvd, hlt, hC⟩))))
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hpS, r, hrS, h6, hdvd, hlt, ?_⟩))))
        intro q hqprime hqdvd hqne
        exact ⟨fun hqS => hS ⟨q, hqS, hqne, hqdvd⟩, fun hqC => hC ⟨q, hqC, hqne, hqdvd⟩⟩
  have hU1 := Finset.card_le_card hcover
  have hU2 := Finset.card_union_le (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        ∃ q, q ∈ S ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1)))
    (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        ∃ q, q ∈ c.primeFactors ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1)) ∪ S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        (∀ q, q.Prime → q ∣ ordCompl[2] (r + 1) → q ≠ p →
          q ∉ S ∧ q ∉ c.primeFactors)))
  have hU3 := Finset.card_union_le (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        ∃ q, q ∈ c.primeFactors ∧ q ≠ p ∧ q ∣ ordCompl[2] (r + 1)))
    (S.filter (fun p => ∃ r ∈ S, 6 * p ≤ r + 1 ∧ p ∣ r + 1 ∧
        p < ordCompl[2] (r + 1) ∧
        (∀ q, q.Prime → q ∣ ordCompl[2] (r + 1) → q ≠ p →
          q ∉ S ∧ q ∉ c.primeFactors)))
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1
