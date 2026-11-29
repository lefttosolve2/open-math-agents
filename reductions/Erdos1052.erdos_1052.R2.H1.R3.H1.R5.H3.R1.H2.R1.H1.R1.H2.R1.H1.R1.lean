import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1

/-! Group supported cyclotomic values by their valuation parities. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset Polynomial

/-- The parity of the valuations on E gives at most two to the cardinality
of E possible squarefree parts, after allowing one exceptional factor. -/
def H1 : Prop :=
  ∀ E : Finset ℕ, ∃ D : Finset ℕ, D.card ≤ 2 ^ E.card ∧ (∀ d ∈ D, d.primeFactors ⊆ E) ∧
    ∀ x t : ℕ, x.primeFactors ⊆ insert t E →
      ∃ d ∈ D, ∃ y : ℕ, y.primeFactors ⊆ insert t E ∧
        (x = d * y ^ 2 ∨ x = t * d * y ^ 2)

/-- Bound distinct largest index primes on a single pair of square twists
of the cyclotomic value, with a common order modulus. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime → ∀ d : ℕ, d.primeFactors ⊆ E →
    ∀ A : Finset ℕ, (∀ a ∈ A,
      (∃ q ∈ a.primeFactors, M + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧ ∃ y : ℕ,
      y.primeFactors ⊆ insert ((2 * a).primeFactors.sup id) E ∧
          ((eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs = d * y ^ 2 ∨
          (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs =
            (2 * a).primeFactors.sup id * d * y ^ 2)) →
    (A.image (fun a => a.primeFactors.sup id)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro decompose bound J
  obtain ⟨M, C, hc⟩ := bound J
  refine ⟨M, 2 ^ J * C, ?_⟩
  intro n hn four E size r hr prime A sub
  obtain ⟨D, count, supp, parts⟩ := decompose E
  let P (d a : ℕ) := ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
    orderOf (p : ZMod r) = 2 * a ∧ ∃ y : ℕ,
      y.primeFactors ⊆ insert ((2 * a).primeFactors.sup id) E ∧
      ((eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs = d * y ^ 2 ∨
      (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs =
        (2 * a).primeFactors.sup id * d * y ^ 2)
  let F (d : ℕ) := (A.filter (P d)).image (fun a => a.primeFactors.sup id)
  have cover : A.image (fun a => a.primeFactors.sup id) ⊆ D.biUnion F := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
    obtain ⟨_, _, p, hp, odd, exp, ord, support⟩ := mem_filter.mp (sub ha)
    obtain ⟨d, hd, y, hy⟩ := parts _ _ support
    exact mem_biUnion.mpr ⟨d, hd, mem_image_of_mem _ (mem_filter.mpr
      ⟨ha, p, hp, odd, exp, ord, y, hy⟩)⟩
  calc
    _ ≤ (D.biUnion F).card := card_le_card cover
    _ ≤ ∑ d ∈ D, (F d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ D, C := sum_le_sum fun d hd =>
      hc n hn four E size r hr prime d (supp d hd) _ fun a ha =>
        ⟨(mem_filter.mp (sub (mem_filter.mp ha).1)).2.1, (mem_filter.mp ha).2⟩
    _ = D.card * C := by simp
    _ ≤ 2 ^ J * C := Nat.mul_le_mul_right C (count.trans (Nat.pow_le_pow_right (by decide) size))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
