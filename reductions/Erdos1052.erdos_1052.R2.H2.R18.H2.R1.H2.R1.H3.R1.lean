import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R1

open Polynomial

/-- The binary cyclotomic value exceeds its even index from ten onward. -/
def H1 : Prop :=
  ∀ a : ℕ, 5 ≤ a → 2*a < ((cyclotomic (2*a) ℤ).eval 2).natAbs

/-- Below the index, the entire prime power contribution divides the index. -/
def H2 : Prop :=
  ∀ n p k : ℕ, 1 < n → p.Prime → p ≤ n →
    p^k ∣ ((cyclotomic n ℤ).eval 2).natAbs → p^k ∣ n

/-- The top cyclotomic factor at even index belongs to the plus factor. -/
def H3 : Prop :=
  ∀ a : ℕ, 0 < a → ((cyclotomic (2*a) ℤ).eval 2).natAbs ∣ 2^a + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1.H3 := by
  intro growth valuation factor a ha
  by_contra hn
  have hdiv : ((cyclotomic (2*a) ℤ).eval 2).natAbs ∣ 2*a := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).2
    intro p k hp hpk
    by_cases hk : k = 0
    · simp [hk]
    apply valuation _ p k (by omega) hp _ hpk
    by_contra! hlarge
    have hd : p ∣ p^k := dvd_pow_self p hk
    exact hn ⟨p, hp, hd.trans (hpk.trans (factor a (by omega))), by omega⟩
  exact (growth a ha).not_ge (Nat.le_of_dvd (by omega) hdiv)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R1
