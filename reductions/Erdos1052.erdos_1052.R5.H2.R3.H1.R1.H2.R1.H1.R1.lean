import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ m r k : ℕ, r.Prime → 5 ≤ r →
    m.Coprime r → 2 ∈ m.primeFactors →
    1 + 2 ^ m.factorization 2 = r * k →
    (r + 1) * k * (∏ q ∈ m.primeFactors.erase 2, (1 + q ^ m.factorization q)) = 2 * m →
    2 * padicValNat 2 m < r + 1 → ∀ p : ℕ, p.Prime → p ∣ r + 1 → p ≤ B

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ E : ℕ, ∀ m r k : ℕ, r.Prime → 5 ≤ r →
    m.Coprime r → 2 ∈ m.primeFactors →
    1 + 2 ^ m.factorization 2 = r * k →
    (r + 1) * k * (∏ q ∈ m.primeFactors.erase 2, (1 + q ^ m.factorization q)) = 2 * m →
    2 * padicValNat 2 m < r + 1 → ∀ j : ℕ, p ^ j ∣ r + 1 → j ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨B, hB⟩ hlocal
  have bounds (p : ℕ) : ∃ E : ℕ, ∀ m r k : ℕ, r.Prime → 5 ≤ r →
    m.Coprime r → 2 ∈ m.primeFactors →
    1 + 2 ^ m.factorization 2 = r * k →
    (r + 1) * k * (∏ q ∈ m.primeFactors.erase 2, (1 + q ^ m.factorization q)) = 2 * m →
    2 * padicValNat 2 m < r + 1 → ∀ j : ℕ, p.Prime → p ^ j ∣ r + 1 → j ≤ E := by
    by_cases hp : p.Prime
    · obtain ⟨E, hE⟩ := hlocal p hp
      exact ⟨E, fun m r k hr hf hc ht hk hb he j _ => hE m r k hr hf hc ht hk hb he j⟩
    · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ h => (hp h).elim⟩
  choose E hE using bounds
  let D := ∑ p ∈ Finset.range (B + 1), E p
  refine ⟨B.factorial ^ D, ?_⟩
  intro m r k ha hr hf hc ht hk hb
  by_contra! he
  have hd : r + 1 ∣ B.factorial ^ D := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro p j hp hj
    cases j with
    | zero => simp
    | succ j =>
      have hpd := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) hj
      have hle := hB m r k hr hf hc ht hk hb he p hp hpd
      have hmem : p ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
      have hexp : E p ≤ D := Finset.single_le_sum (fun i _ => Nat.zero_le (E i)) hmem
      exact dvd_trans (pow_dvd_pow p ((hE p m r k hr hf hc ht hk hb he _ hp hj).trans hexp))
        (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hle) D)
  have := Nat.le_of_dvd (pow_pos (Nat.factorial_pos B) D) hd
  omega

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1_H1_R1
