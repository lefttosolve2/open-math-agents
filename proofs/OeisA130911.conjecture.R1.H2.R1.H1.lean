import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1

/-!
Signed counting identity for the binary weights of primes.

Uses the definitions and the proved lemma a_4 from
FormalConjectures/OEIS/130911.lean at commit 9097e2f90e66.
Source license: Apache-2.0.
-/

open scoped BigOperators

private theorem oeis130911_signed_sum (s : Finset ℕ) :
    (∑ i ∈ s, OeisA130911.signWeight (Nat.nth Nat.Prime i)) =
      2 * ((s.filter
        (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card : ℤ)
        - (s.card : ℤ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ih,
      Finset.card_insert_of_notMem hi, Finset.filter_insert]
    by_cases hp : (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1
    · have hnf :
          i ∉ s.filter
            (fun j => (Nat.digits 2 (Nat.nth Nat.Prime j)).sum % 2 = 1) := by
        intro hm
        exact hi (Finset.mem_filter.mp hm).1
      have hw :
          OeisA130911.signWeight (Nat.nth Nat.Prime i) = 1 := by
        simp [OeisA130911.signWeight, hp]
      rw [hw, if_pos hp, Finset.card_insert_of_notMem hnf]
      push_cast
      ring
    · have hw :
          OeisA130911.signWeight (Nat.nth Nat.Prime i) = -1 := by
        simp [OeisA130911.signWeight, hp]
      rw [hw, if_neg hp]
      push_cast
      ring

private theorem oeis130911_tail_identity (n : ℕ) (hn : 4 ≤ n) :
    OeisA130911.a n =
      2 * (((Finset.Ico 4 n).filter
        (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card : ℤ)
        - ((n - 4 : ℕ) : ℤ) := by
  have hsplit :
      Finset.range n = Finset.range 4 ∪ Finset.Ico 4 n := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hd : Disjoint (Finset.range 4) (Finset.Ico 4 n) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ico] at hj
    omega
  have ha :
      OeisA130911.a n =
        ∑ i ∈ Finset.Ico 4 n,
          OeisA130911.signWeight (Nat.nth Nat.Prime i) := by
    calc
      OeisA130911.a n =
          OeisA130911.a 4 +
            ∑ i ∈ Finset.Ico 4 n,
              OeisA130911.signWeight (Nat.nth Nat.Prime i) := by
        unfold OeisA130911.a
        rw [hsplit, Finset.sum_union hd]
      _ = _ := by rw [OeisA130911.a_4, zero_add]
  rw [ha, oeis130911_signed_sum, Nat.card_Ico]

theorem OMA.solution :
    OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA130911_conjecture_R1_H2_R1.H1
  intro h n hn
  have h4 : 4 ≤ n := by omega
  have hc := h n hn
  rw [oeis130911_tail_identity n h4]
  omega
