import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1_H2_R1

-- Primitive divisor at exponent twice e (the Zsigmondy exceptions are excluded).
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → 5 ≤ q → 3 ≤ e → Odd e →
    ∃ t : ℕ, t.Prime ∧ 2 < t ∧ t ∣ 1 + q ^ e ∧
      orderOf (q : ZMod t) = 2 * e

-- A reciprocal pair of local divisibilities.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m q e : ℕ, 0 < m → A < padicValNat 2 m →
    q.Prime → 5 ≤ q → m.Coprime q → 3 ≤ e → Odd e →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ e) =
      2 * m * q ^ e →
    ∀ t ∈ m.primeFactors, orderOf (q : ZMod t) = 2 * e →
      q ∣ 1 + t ^ m.factorization t →
      ∀ s ∈ m.primeFactors, s ≠ t → q ∣ 1 + s ^ m.factorization s →
        q ≤ 2 * padicValNat 2 m

-- Two incoming primes distinct from the primitive outgoing prime.
def H3 : Prop :=
  ∃ A : ℕ, ∀ m q e : ℕ, 0 < m → A < padicValNat 2 m →
    q.Prime → 5 ≤ q → m.Coprime q → 3 ≤ e → Odd e →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ e) =
      2 * m * q ^ e →
    ∀ t ∈ m.primeFactors, orderOf (q : ZMod t) = 2 * e →
    ∀ p ∈ m.primeFactors, ∀ r ∈ m.primeFactors, r ≠ p → p ≠ t → r ≠ t →
      q ∣ 1 + p ^ m.factorization p → q ∣ 1 + r ^ m.factorization r →
        q ≤ 2 * padicValNat 2 m

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1.H2 := by
  rintro hprim ⟨A, hrec⟩ ⟨B, hdis⟩
  refine ⟨max A B, ?_⟩
  intro m q e hm ha hq h5 hc he ho hb p hp r hr hrp hqp hqr
  obtain ⟨t, ht, ht2, hd, hord⟩ := hprim q e hq h5 he ho
  have hprod : t ∣ 2 * m * q ^ e := hb ▸ hd.trans (dvd_mul_left _ _)
  have htm : t ∣ m := by
    rcases ht.dvd_mul.mp hprod with h | h
    · rcases ht.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega
      · exact h
    · have : t ∣ 1 := (Nat.dvd_add_iff_left h).mpr hd
      have := Nat.le_of_dvd (by decide : 0 < 1) this
      omega
  have htmem := Nat.mem_primeFactors.mpr ⟨ht, htm, hm.ne'⟩
  have hcycle := hrec m q e hm (lt_of_le_of_lt (le_max_left ..) ha) hq h5 hc he ho hb t htmem hord
  by_cases hpt : p = t
  · subst p
    exact hcycle hqp r hr hrp hqr
  by_cases hrt : r = t
  · subst r
    exact hcycle hqr p hp hpt hqp
  exact hdis m q e hm (lt_of_le_of_lt (le_max_right ..) ha) hq h5 hc he ho hb
    t htmem hord p hp r hr hrp hpt hrt hqp hqr

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R1_H2_R1_H2_R1
