import OMAReductions.R_oeis_a203533_R1

-- Reduction oeis-a203533.R1.H2.R1 of step oeis-a203533.R1.H2
-- Credit: @para1lel

/-! A block of length `q` contributes `(q-1)/2` surplus pairs. Deleting a
single point from `[1,n]` costs at most `n/q+1` pairs. Thus moduli larger
than four times the number of omitted primes and the point `1` are settled
uniformly, even for odd composite moduli that are not prime powers. -/

open Finset OMA.S_oeis_a203533

namespace OMA.R_oeis_a203533_R1_H2_R1

/-- Uniform large-modulus estimate for the first `n` composites. -/
def H1 : Prop := ∀ q n : ℕ, Odd q → 4 * (n.primeCounting + 1) < q →
    (∑ j ∈ range n, j / q) ≤
      ∑ j ∈ Icc 1 n, #((Ico 1 j).filter fun i ↦ q ∣ c i + c j)

/-- The remaining comparison only concerns small odd prime powers. -/
def H2 : Prop := ∀ p n k : ℕ, p.Prime → p ≠ 2 → 1 ≤ k → p^k ≤ 4 * (n.primeCounting + 1) →
    (∑ j ∈ range n, j / p^k) ≤
      ∑ j ∈ Icc 1 n, #((Ico 1 j).filter fun i ↦ p^k ∣ c i + c j)

theorem main : H1 → H2 → OMA.R_oeis_a203533_R1.H2 := by
  intro large small p n k hp hp₂ hk
  rcases le_or_gt (p^k) (4 * (n.primeCounting + 1)) with h | h
  · exact small p n k hp hp₂ hk h
  · exact large _ n ((hp.odd_of_ne_two hp₂).pow) h

end OMA.R_oeis_a203533_R1_H2_R1
