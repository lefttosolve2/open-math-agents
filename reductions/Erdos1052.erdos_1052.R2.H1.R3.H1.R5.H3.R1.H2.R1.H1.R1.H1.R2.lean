import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R2

open Polynomial Finset

def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p ≠ 2 → (∃ q ∈ a.primeFactors, 3 < q) →
    (2 * a).primeFactors.sup id < (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs

def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → 2 < m →
    (∀ r ∈ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs.primeFactors,
      orderOf (p : ZMod r) ≠ m) →
    (eval (p : ℤ) (cyclotomic m ℤ)).natAbs ≤ m.primeFactors.sup id

def H3 : Prop :=
  ∀ p a r : ℕ, r.Prime → 0 < a → orderOf (p : ZMod r) = 2 * a →
    (2 * a).primeFactors.sup id < r ∧ a ∣ (r - 1) / 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro growth exceptional arithmetic p a hp odd rough
  obtain ⟨q, hq, hbig⟩ := rough
  have qa := Nat.le_of_mem_primeFactors hq
  have size := growth p a hp odd ⟨q, hq, hbig⟩
  by_contra missing
  apply (not_le_of_gt size) (exceptional p (2 * a) hp (by omega) ?_)
  intro r hr ord
  obtain ⟨large, divides⟩ := arithmetic p a r (Nat.prime_of_mem_primeFactors hr) (by omega) ord
  exact missing ⟨r, hr, large, ord, divides⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H1_R2
