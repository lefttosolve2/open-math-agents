import OMAStatements.S_mo_488757

-- Reduction mo-488757.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_488757_R1

open OMA.S_mo_488757

def H1 : Prop := ∀ (a b : ℕ → ℤ) (c : ℕ → ℚ) (R : ℕ → ℕ → ℚ), a 0 = 0 → a 1 ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → b n = (n : ℤ) * a (n + 1) * a 1 ^ (n - 1) -
      ∑ j ∈ Finset.Icc 1 (n - 1),
        ((n + 1).choose (j + 1) : ℤ) * a (n - j + 1) * a 1 ^ (n - j - 1) * b j) →
    c 0 = 0 →
    (PowerSeries.subst (egf c) (egf fun n => (a n : ℚ)) : PowerSeries ℚ) = PowerSeries.X →
    (∀ n : ℕ, R n n = 1 / (a 1 : ℚ) ^ n) →
    (∀ n k : ℕ, 1 ≤ k → k < n → R n k = 1 / ((n : ℚ) - (k : ℚ)) *
      ∑ j ∈ Finset.Icc 2 (n - k + 1),
        (b (j - 1) : ℚ) / (a 1 : ℚ) ^ (j - 1) * gchoose (-(k : ℤ)) j * R n (k + j - 1)) →
    ((∀ n k : ℕ, 1 ≤ k → k < n →
        expCoeff (egf fun n => (a n : ℚ)) n k = 1 / ((n : ℚ) - (k : ℚ)) *
          ∑ j ∈ Finset.Icc 2 (n - k + 1),
            (b (j - 1) : ℚ) / (a 1 : ℚ) ^ (j - 1) * (n.choose j : ℚ) *
              expCoeff (egf fun n => (a n : ℚ)) (n - j + 1) k) ∧
      (∀ n : ℕ, expCoeff (egf fun n => (a n : ℚ)) n n = (a 1 : ℚ) ^ n))

def H2 : Prop := ∀ (a b : ℕ → ℤ) (c : ℕ → ℚ) (R : ℕ → ℕ → ℚ), (∀ n : ℕ, 1 ≤ n → (-1 : ℚ) ^ (n - 1) * R n 1 = c n)

def H3 : Prop := ∀ (a b : ℕ → ℤ) (c : ℕ → ℚ) (R : ℕ → ℕ → ℚ), (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      R n k = expCoeff (egf fun m => if m = 0 then 0 else R m 1) n k)

def H4 : Prop := ∀ (a b : ℕ → ℤ) (c : ℕ → ℚ) (R : ℕ → ℕ → ℚ), (a 1 = 1 → ∀ e : ℕ → ℚ,
      (∀ n : ℕ, 1 ≤ n → e n = (n : ℚ) * ((-1 : ℚ) ^ n * c (n + 1)) -
        ∑ j ∈ Finset.Icc 1 (n - 1),
          ((n + 1).choose (j + 1) : ℚ) * ((-1 : ℚ) ^ (n - j) * c (n - j + 1)) * e j) →
      (∀ n k : ℕ, 1 ≤ k → k < n →
        expCoeff (egf fun n => (a n : ℚ)) n k = 1 / ((n : ℚ) - (k : ℚ)) *
          ∑ j ∈ Finset.Icc 2 (n - k + 1),
            e (j - 1) * gchoose (-(k : ℤ)) j *
              expCoeff (egf fun n => (a n : ℚ)) n (k + j - 1)) ∧
      (∀ n : ℕ, expCoeff (egf fun n => (a n : ℚ)) n n = 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_488757.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_488757_R1
