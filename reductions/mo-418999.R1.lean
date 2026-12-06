import OMAStatements.S_mo_418999

-- Reduction mo-418999.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_418999_R1

open OMA.S_mo_418999

def H1 : Prop := (∀ (k g : ℕ) (_hg : 1 ≤ g) (r : ℝ) (_hr0 : 0 < r) (_hr1 : r < 1),
      ((unweightedSum k g : ℂ) =
        -1 - 2 * (Real.pi : ℂ) * Complex.I *
          resAtZero (fun t =>
            (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) /
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) r) ∧
      ((alternatingSum k g : ℂ) =
        -(-1 : ℂ) ^ (k + 1) - 2 * (Real.pi : ℂ) * Complex.I *
          resAtZero (fun t =>
            (Complex.sin ((Real.pi : ℂ) * t / (2 * (k : ℂ) + 2))) ^ (-(2 * (g : ℤ))) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * t) /
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) - 1)) r))

def H2 : Prop := (∀ (k g : ℕ),
      unweightedSum k g = cosecEvenSum (2 * k + 2) g - 1 ∧
      alternatingSum k g =
        2 * cosecEvenSum (k + 1) g - cosecEvenSum (2 * k + 2) g - (-1 : ℝ) ^ (k + 1))

def H3 : Prop := (∀ (m : ℕ) (_hm : 1 ≤ m),
      cosecEvenSum m 1 = ((m : ℝ) ^ 2 - 1) / 3 ∧
      cosecEvenSum m 2 = ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 + 11) / 45)

def H4 : Prop := (∀ (m : ℕ) (_hm : 1 ≤ m) (z : ℂ),
      Complex.sin z ≠ 0 → Complex.sin ((m : ℂ) * z) ≠ 0 →
      (∀ n ∈ Finset.Icc 1 (m - 1),
        Complex.sin z ^ 2 ≠ Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2) →
      ∑ n ∈ Finset.Icc 1 (m - 1),
        (Complex.sin z * Complex.cos z) /
          (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (m : ℂ)) ^ 2 - Complex.sin z ^ 2) =
        Complex.cos z / Complex.sin z -
          (m : ℂ) * (Complex.cos ((m : ℂ) * z) / Complex.sin ((m : ℂ) * z))) ∧ (∀ (k : ℕ) (z : ℂ),
      Complex.sin z ≠ 0 → Complex.sin ((2 * (k : ℂ) + 2) * z) ≠ 0 →
      (∀ n ∈ Finset.Icc 1 (2 * k + 1),
        Complex.sin z ^ 2 ≠
          Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (2 * (k : ℂ) + 2)) ^ 2) →
      ∑ n ∈ Finset.Icc 1 (2 * k + 1),
        (-1 : ℂ) ^ n * (Complex.sin z * Complex.cos z) /
          (Complex.sin ((n : ℂ) * (Real.pi : ℂ) / (2 * (k : ℂ) + 2)) ^ 2 -
            Complex.sin z ^ 2) =
        Complex.cos z / Complex.sin z -
          (2 * (k : ℂ) + 2) / Complex.sin ((2 * (k : ℂ) + 2) * z))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_418999.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_418999_R1
