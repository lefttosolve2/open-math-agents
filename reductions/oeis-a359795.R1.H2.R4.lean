import OMAReductions.R_oeis_a359795_R1

/-!
A cardinality test for the odd cross-family collision in A359795. The
normalized weighted sum is maximized by the initial interval of indices.
The two support sizes must therefore pass an arithmetic test involving only
the two initial intervals and a relative power of two. The bound behind
the test holds for all support sizes and all rising-factorial parameters.
The cross-family characterization is from the merged R1.
Credit: @sunidhiashtekar
-/

namespace OMA.R_oeis_a359795_R1_H2_R4

/-- The leading monomial is a lower bound. The initial interval gives the sharp
upper bound after normalization by the product of the weights. -/
def H1 : Prop :=
  let W (b : ℕ) (S : Finset ℕ) :=
    ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ j ∈ I, 2 ^ (j+1)
  let M (S : Finset ℕ) := ∑ j ∈ S, (j+1)
  ∀ (b : ℕ) (S : Finset ℕ), b.ascFactorial S.card * 2 ^ M S ≤ W b S ∧
    W b S * 2 ^ M (Finset.range S.card) ≤ W b (Finset.range S.card) * 2 ^ M S

/-- Only cardinality pairs whose normalized intervals can overlap at a dyadic
scale remain. In particular the hypothesis no longer includes the pair (5,5). -/
def H2 : Prop :=
  let W (b : ℕ) (S : Finset ℕ) :=
    ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ j ∈ I, 2 ^ (j+1)
  let M (S : Finset ℕ) := ∑ j ∈ S, (j+1)
  ∀ S T : Finset ℕ, Odd S.card → Odd T.card →
    (∃ u v : ℕ,
      (3:ℕ).ascFactorial T.card * 2 ^ v * 2 ^ M (Finset.range S.card) ≤
        W 1 (Finset.range S.card) * 2 ^ u ∧
      (1:ℕ).ascFactorial S.card * 2 ^ u * 2 ^ M (Finset.range T.card) ≤
        W 3 (Finset.range T.card) * 2 ^ v) →
    W 1 S ≠ W 3 T

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1.H2 := by
  intro bound remaining S T hs ht collide
  have h : (∑ I ∈ S.powerset, (1:ℕ).ascFactorial I.card * ∏ j ∈ I, 2 ^ (j+1)) =
    ∑ I ∈ T.powerset, (3:ℕ).ascFactorial I.card * ∏ j ∈ I, 2 ^ (j+1) := by
    simpa only [Nat.one_ascFactorial] using collide
  apply remaining S T hs ht _ h
  obtain ⟨loS, hiS⟩ := bound 1 S
  obtain ⟨loT, hiT⟩ := bound 3 T
  refine ⟨∑ j ∈ S, (j+1), ∑ j ∈ T, (j+1), ?_, ?_⟩
  · exact (Nat.mul_le_mul_right _ (loT.trans_eq h.symm)).trans hiS
  · exact (Nat.mul_le_mul_right _ (loS.trans_eq h)).trans hiT

end OMA.R_oeis_a359795_R1_H2_R4
