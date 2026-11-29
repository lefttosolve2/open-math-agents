import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset Polynomial

/-- A large largest index prime cannot divide the cyclotomic value twice. -/
def H1 : Prop :=
  ∀ a p : ℕ, p.Prime → (∃ q ∈ a.primeFactors, 2 < q) →
    let t := (2 * a).primeFactors.sup id
    ¬ t ^ 2 ∣ (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs

/-- Uniformity for square factors supported entirely on the fixed set. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime → ∀ d : ℕ, d.primeFactors ⊆ E →
    ∀ A : Finset ℕ, (∀ a ∈ A,
      (∃ q ∈ a.primeFactors, M + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧ ∃ y : ℕ,
      y.primeFactors ⊆ E ∧
          ((eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs = d * y ^ 2 ∨
          (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs =
            (2 * a).primeFactors.sup id * d * y ^ 2)) →
    (A.image (fun a => a.primeFactors.sup id)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro valuation bound J
  obtain ⟨M, C, hc⟩ := bound J
  refine ⟨M, C, ?_⟩
  intro n hn four E size r hr prime d hd A hA
  apply hc n hn four E size r hr prime d hd A
  intro a ha
  obtain ⟨large, p, hp, odd, exp, ord, y, supp, twist⟩ := hA a ha
  refine ⟨large, p, hp, odd, exp, ord, y, ?_, twist⟩
  intro t ht
  rcases mem_insert.mp (supp ht) with eq | inside
  · subst t
    exfalso
    obtain ⟨q, hq, hlarge⟩ := large
    apply valuation a p (Nat.prime_of_mem_primeFactors hp) ⟨q, hq, by omega⟩
    have hy := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors ht) 2
    rcases twist with h | h <;> rw [h] <;> exact dvd_mul_of_dvd_right hy _
  · exact inside

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
