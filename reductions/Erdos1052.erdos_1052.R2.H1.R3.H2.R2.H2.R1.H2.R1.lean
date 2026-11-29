import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1
import Mathlib

/-!
# Split omitted-prime valuation mass into single-hit and multi-hit rows

We decompose the omitted-prime valuation sum
`∑ r ∈ R \ U, ∑ q ∈ E, (q + 1).factorization r`
by swapping the order of summation and partitioning `E` according to the
row weight `w(q) = ∑ r ∈ R \ U, (q + 1).factorization r`:
- Rows with `w(q) = 0` contribute `0`.
- Rows with `w(q) = 1` (single-hit rows, where `q + 1` has a unique omitted
  repeated prime factor counted with multiplicity) contribute `1` each,
  bounded by `H1`.
- Rows with `2 ≤ w(q)` (multi-hit rows, where `q + 1` is divisible by a
  square of an omitted prime or by two distinct omitted primes) have their
  total valuation mass bounded by `H2`.

Setting `B = B₁ + B₂` preserves the cutoff hypothesis `B < r ^ n.factorization r`
for both `B₁` and `B₂`, combining the two bounds into the parent statement.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1_H2_R1

/-- Bound the number of exceptional simple primes `q ∈ E` whose successor `q + 1`
has total omitted-prime valuation exactly `1`. -/
def H1 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q + 1 ∧
        (ordCompl[2] (q + 1) = 1 ∨ ordCompl[2] (q + 1) ∈ P))).card ≤ A →
      let E := P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
        ∀ r ∈ U, ¬ r ∣ q + 1)
      (E.filter (fun q => (∑ r ∈ R \ U, (q + 1).factorization r) = 1)).card ≤ B

/-- Bound the omitted-prime valuation mass over exceptional simple primes `q ∈ E`
whose successor `q + 1` has total omitted-prime valuation at least `2`. -/
def H2 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q + 1 ∧
        (ordCompl[2] (q + 1) = 1 ∨ ordCompl[2] (q + 1) ∈ P))).card ≤ A →
      let E := P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
        ∀ r ∈ U, ¬ r ∣ q + 1)
      let E2 := E.filter (fun q => 2 ≤ ∑ r ∈ R \ U, (q + 1).factorization r)
      (∑ q ∈ E2, ∑ r ∈ R \ U, (q + 1).factorization r) ≤ B

lemma sum_eq_card_eq_one_add_sum_ge_two {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℕ) :
    ∑ x ∈ s, w x =
      (s.filter (fun x => w x = 1)).card +
      ∑ x ∈ s.filter (fun x => 2 ≤ w x), w x := by
  have hsplit1 :
      ∑ x ∈ s, w x =
        ∑ x ∈ s.filter (fun x => w x = 1), w x +
        ∑ x ∈ s.filter (fun x => ¬ w x = 1), w x := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have h1 : ∑ x ∈ s.filter (fun x => w x = 1), w x = (s.filter (fun x => w x = 1)).card := by
    calc
      ∑ x ∈ s.filter (fun x => w x = 1), w x = ∑ _x ∈ s.filter (fun x => w x = 1), 1 := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      _ = (s.filter (fun x => w x = 1)).card := by simp
  have h2 :
      ∑ x ∈ s.filter (fun x => ¬ w x = 1), w x =
        ∑ x ∈ s.filter (fun x => 2 ≤ w x), w x := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxs, hge⟩
      exact Finset.mem_filter.mpr ⟨hxs, by omega⟩
    · intro x hx hnot
      rcases Finset.mem_filter.mp hx with ⟨hxs, hne1⟩
      have hlt2 : ¬ 2 ≤ w x := fun hge => hnot (Finset.mem_filter.mpr ⟨hxs, hge⟩)
      omega
  rw [hsplit1, h1, h2]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1.H2 := by
  classical
  intro hsingle hmulti c A
  obtain ⟨B1, hB1⟩ := hsingle c A
  obtain ⟨B2, hB2⟩ := hmulti c A
  refine ⟨B1 + B2, ?_⟩
  intro n hn P R hcard U hU hprod horder hne hlarge hdyadic E
  have hlarge1 : ∀ r ∈ R \ U, B1 < r ^ n.factorization r := fun r hr =>
    lt_of_le_of_lt (Nat.le_add_right B1 B2) (hlarge r hr)
  have hlarge2 : ∀ r ∈ R \ U, B2 < r ^ n.factorization r := fun r hr =>
    lt_of_le_of_lt (Nat.le_add_left B2 B1) (hlarge r hr)
  have h1 := hB1 n hn hcard U hU hprod horder hne hlarge1 hdyadic
  have h2 := hB2 n hn hcard U hU hprod horder hne hlarge2 hdyadic
  rw [Finset.sum_comm]
  rw [sum_eq_card_eq_one_add_sum_ge_two E (fun q => ∑ r ∈ R \ U, (q + 1).factorization r)]
  exact Nat.add_le_add h1 h2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1_H2_R1
