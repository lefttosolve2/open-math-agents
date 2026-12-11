import OMAStatements.S_mo_195198

open MeasureTheory Set

namespace OMA.R_mo_195198_R1

/-- Interpret a finite Dirichlet solution as the difference of first-exit probabilities. -/
def H1 : Prop :=
  ∀ (p : PMF ℤ) (a b n : ℕ), 0 < a → 0 < b → 0 < n →
    p.support ⊆ Icc (-(a : ℤ)) b → p (-(a : ℤ)) ≠ 0 → p b ≠ 0 →
    ∀ h : ℤ → ℝ,
      (∀ x ∈ Icc (1 - (n : ℤ) - a) (-(n : ℤ)), h x = -1) →
      (∀ x ∈ Icc (n : ℤ) ((n : ℤ) + b - 1), h x = 1) →
      (∀ x ∈ Ioo (-(n : ℤ)) (n : ℤ),
        h x = ∑ j ∈ Finset.Icc (-(a : ℤ)) b, (p j).toReal * h (x + j)) →
      h 0 = 0 →
      let μ := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
      let E := fun s : ℤ => {w : ℕ → ℤ | ∃ t : ℕ,
        (n : ℤ) ≤ s * (∑ i ∈ Finset.range t, w i) ∧
        ∀ k < t, (∑ i ∈ Finset.range k, w i).natAbs < n}
      μ (E 1) = μ (E (-1))

/-- Propagate the finite tests with the constant-coefficient recurrence on all integers.
The count is the dimension bound for the tensor product of the augmented boundary rows. -/
def H2 : Prop :=
  ∀ (p : PMF ℤ) (a b : ℕ), 0 < a → 0 < b →
    p.support ⊆ Icc (-(a : ℤ)) b → p (-(a : ℤ)) ≠ 0 → p b ≠ 0 →
    let S := fun n : ℕ => ∃ h : ℤ → ℝ, h 0 = 0 ∧
      (∀ x ∈ Icc (1 - (n : ℤ) - a) (-(n : ℤ)), h x = -1) ∧
      (∀ x ∈ Icc (n : ℤ) ((n : ℤ) + b - 1), h x = 1) ∧
      ∀ x ∈ Ioo (-(n : ℤ)) (n : ℤ),
        h x = ∑ j ∈ Finset.Icc (-(a : ℤ)) b, (p j).toReal * h (x + j)
    (∀ n, 0 < n → n ≤ (a + b + 1) ^ (a + b) → S n) → ∀ n, 0 < n → S n

/-- Find an asymmetric jump law that passes finitely many real linear systems. -/
def H3 : Prop :=
  ∃ (p : PMF ℤ) (a b : ℕ), 0 < a ∧ 0 < b ∧
    p.support ⊆ Icc (-(a : ℤ)) b ∧ p (-(a : ℤ)) ≠ 0 ∧ p b ≠ 0 ∧
    (∃ z : ℤ, p z ≠ p (-z)) ∧
    ∀ n : ℕ, 0 < n → n ≤ (a + b + 1) ^ (a + b) →
      ∃ h : ℤ → ℝ, h 0 = 0 ∧
        (∀ x ∈ Icc (1 - (n : ℤ) - a) (-(n : ℤ)), h x = -1) ∧
        (∀ x ∈ Icc (n : ℤ) ((n : ℤ) + b - 1), h x = 1) ∧
        ∀ x ∈ Ioo (-(n : ℤ)) (n : ℤ),
          h x = ∑ j ∈ Finset.Icc (-(a : ℤ)) b, (p j).toReal * h (x + j)

/-- The determinant propagation bound is from @ilpoli’s note on the problem desk. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_195198.main := by
  intro hExit hPropagate hFind
  obtain ⟨p, a, b, ha, hb, hs, hleft, hright, hasymm, ht⟩ := hFind
  refine ⟨p, (Set.finite_Icc _ _).subset hs, hasymm, 1, zero_lt_one, ?_⟩
  intro n hn
  have hn' : 0 < n := Nat.succ_le_iff.mp hn
  obtain ⟨h, hz, hl, hr, hstep⟩ := hPropagate p a b ha hb hs hleft hright ht n hn'
  exact hExit p a b n ha hb hn' hs hleft hright h hl hr hstep hz

end OMA.R_mo_195198_R1
