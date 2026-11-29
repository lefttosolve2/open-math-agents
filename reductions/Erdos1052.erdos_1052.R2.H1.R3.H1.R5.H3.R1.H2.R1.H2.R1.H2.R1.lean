import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H2_R1

/-! Order the sources by increasing argument and divisibility of their values.
A chain pays its entire divisibility cost at its last source. On an antichain
each later value fails to absorb every earlier value. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H2_R1_H2_R1

open Polynomial Finset

/-- Finite height times width bounds the size of an ordered divisibility family. -/
def H1 : Prop :=
  ∀ (v : ℕ → ℕ) (U : Finset ℕ) (h w : ℕ),
    (∀ C ⊆ U, (∀ p ∈ C, ∀ q ∈ C, p < q → v p ∣ v q) → C.card ≤ h) →
    (∀ A ⊆ U, (∀ p ∈ A, ∀ q ∈ A, p < q → ¬ v p ∣ v q) → A.card ≤ w) →
    U.card ≤ h * w

/-- Bound the length of nested cyclotomic divisors ending at one interior source. -/
def H2 : Prop :=
  ∀ s : ℕ, ∃ L B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ a : ℕ, (∃ q ∈ a.primeFactors, L + 2 < q) →
    let v := fun p : ℕ => (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs
    ∀ x z : ℕ, (∀ t ∈ [x, z], t ∈ n.primeFactors ∧ t ≠ 2 ∧
      n.factorization t = a ∧ (v t).primeFactors.card ≤ s) →
    ∀ t : ℕ, t ∈ n.primeFactors → t ≠ 2 → n.factorization t = a →
    x < t → t < z → v t ∣ Nat.lcm (v x) (v z) →
    ∀ U : Finset ℕ, t ∈ U → (∀ p ∈ U, p ∈ n.primeFactors ∧ p ≠ 2 ∧
      n.factorization p = a ∧ x < p ∧ p ≤ t) →
    (∀ p ∈ U, ∀ q ∈ U, p < q → v p ∣ v q) → U.card ≤ B

/-- Bound the width among cyclotomic divisors of the endpoint lcm. -/
def H3 : Prop :=
  ∀ s : ℕ, ∃ L B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ a : ℕ, (∃ q ∈ a.primeFactors, L + 2 < q) →
    let v := fun p : ℕ => (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs
    ∀ x z : ℕ, (∀ t ∈ [x, z], t ∈ n.primeFactors ∧ t ≠ 2 ∧
      n.factorization t = a ∧ (v t).primeFactors.card ≤ s) →
    ∀ U : Finset ℕ, (∀ p ∈ U, p ∈ n.primeFactors ∧ p ≠ 2 ∧
      n.factorization p = a ∧ x < p ∧ p < z ∧
      v p ∣ Nat.lcm (v x) (v z)) →
    (∀ p ∈ U, ∀ q ∈ U, p < q → ¬ v p ∣ v q) → U.card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H2_R1.H2 := by
  intro size chains width s
  obtain ⟨L, h, hc⟩ := chains s
  obtain ⟨M, w, hw⟩ := width s
  refine ⟨max L M, h * w, ?_⟩
  intro n hn four a rough
  obtain ⟨r, hr, hlarge⟩ := rough
  intro v x z ends U sources
  apply size (fun p : ℕ => (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs) U
  · intro C sub ordered
    by_cases he : C.Nonempty
    · let t := C.max' he
      have ht : t ∈ C := C.max'_mem he
      obtain ⟨tn, odd, exp, xt, tz, dvd⟩ := sources t (sub ht)
      refine hc n hn four a ⟨r, hr, by omega⟩ x z ends t tn odd exp xt tz dvd C ht ?_ ordered
      intro p hp
      obtain ⟨pn, po, pe, xp, _⟩ := sources p (sub hp)
      exact ⟨pn, po, pe, xp, C.le_max' p hp⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  · intro A sub ordered
    exact hw n hn four a ⟨r, hr, by omega⟩ x z ends A (fun p hp => sources p (sub hp)) ordered

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H2_R1_H2_R1
