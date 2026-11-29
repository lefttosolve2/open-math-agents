import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1

-- A single local unitary divisor sum contains the entire prime power.
def H1 : Prop :=
  ∃ A : ℕ, ∀ m q e : ℕ, 0 < m → A < padicValNat 2 m →
    q.Prime → 5 ≤ q → m.Coprime q → 3 ≤ e → Odd e →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ e) =
      2 * m * q ^ e →
    ∀ p ∈ m.primeFactors, q ^ e ∣ 1 + p ^ m.factorization p →
      q ≤ 2 * padicValNat 2 m

-- In the distributed case two distinct local sums vanish modulo q.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m q e : ℕ, 0 < m → A < padicValNat 2 m →
    q.Prime → 5 ≤ q → m.Coprime q → 3 ≤ e → Odd e →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ e) =
      2 * m * q ^ e →
    ∀ p ∈ m.primeFactors, ∀ r ∈ m.primeFactors, r ≠ p →
      q ∣ 1 + p ^ m.factorization p → q ∣ 1 + r ^ m.factorization r →
      q ≤ 2 * padicValNat 2 m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1.H2 := by
  rintro ⟨A, hlocal⟩ ⟨B, hpair⟩
  refine ⟨max A B, ?_⟩
  intro m d hm hd hab hsum q e hq hfive hcop he hodd hratio
  let f := fun p : ℕ => 1 + p ^ m.factorization p
  change (∏ p ∈ m.primeFactors, f p) + d = 2 * m at hsum
  have hs : (∏ p ∈ m.primeFactors, f p) = d * q ^ e := by
    rw [Nat.mul_add, Nat.mul_one] at hratio
    omega
  have hbalance : (∏ p ∈ m.primeFactors, f p) * (1 + q ^ e) = 2 * m * q ^ e := by
    rw [hs, ← hratio]
    ring
  have hpow : q ^ e ∣ ∏ p ∈ m.primeFactors, f p := hs ▸ dvd_mul_left _ _
  have hdiv := (dvd_pow_self q (by omega : e ≠ 0)).trans hpow
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff f).mp hdiv
  by_cases hex : ∃ r ∈ m.primeFactors.erase p, q ∣ f r
  · obtain ⟨r, hr, hqr⟩ := hex
    obtain ⟨hrp, hrm⟩ := Finset.mem_erase.mp hr
    exact hpair m q e hm (lt_of_le_of_lt (le_max_right ..) hab) hq hfive hcop
      he hodd hbalance p hp r hrm hrp hqp hqr
  · have hc : q.Coprime (∏ r ∈ m.primeFactors.erase p, f r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr =>
        hq.coprime_iff_not_dvd.mpr fun h => hex ⟨r, hr, h⟩
    rw [← Finset.mul_prod_erase m.primeFactors f hp] at hpow
    exact hlocal m q e hm (lt_of_le_of_lt (le_max_left ..) hab) hq hfive hcop
      he hodd hbalance p hp ((hc.pow_left e).dvd_of_dvd_mul_right hpow)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1
