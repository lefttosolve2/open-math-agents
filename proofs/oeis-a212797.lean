import OMAStatements.S_oeis_a212797
import Mathlib

namespace OMA.ProofA212797

open OMA.S_oeis_a212797

def firstResidual (n : ℕ) : ℤ :=
  a (n + 1) - (16 * c (n + 2) + 3 * c (n + 1) -
    16 * (g (n + 1) - 6 * g n) - (n + 1 : ℕ))

def secondResidual (n : ℕ) : ℤ :=
  a (n + 3) - (3 * g (n + 2) - 2 * g (n + 1) + 3 * g n - (n + 3 : ℕ))

-- The polynomial is (X - 1)^2 * (X^2 - 6*X + 1)^2.
def satisfies (f : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, f (n + 6) = 14 * f (n + 5) - 63 * f (n + 4) + 100 * f (n + 3) -
    63 * f (n + 2) + 14 * f (n + 1) - f n

lemma zeroFrom (f : ℕ → ℤ) (step : satisfies f)
    (base : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0)
    (n : ℕ) : f n = 0 := by
  have consecutive (m : ℕ) :
      f m = 0 ∧ f (m + 1) = 0 ∧ f (m + 2) = 0 ∧
        f (m + 3) = 0 ∧ f (m + 4) = 0 ∧ f (m + 5) = 0 := by
    induction m with
    | zero => exact base
    | succ m ih =>
      rcases ih with ⟨h0, h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      change f (m + 6) = 0
      simp only [step m, h0, h1, h2, h3, h4, h5, mul_zero, sub_zero, add_zero]
  exact (consecutive n).1

lemma firstStep : satisfies firstResidual := by
  intro n
  simp only [firstResidual, a, squareTriIndex, c, g, Nat.cast_add, Nat.cast_ofNat]
  ring

lemma secondStep : satisfies secondResidual := by
  intro n
  simp only [secondResidual, a, squareTriIndex, g, Nat.cast_add, Nat.cast_ofNat]
  ring

end OMA.ProofA212797

open OMA.S_oeis_a212797 OMA.ProofA212797 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a212797.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    exact sub_eq_zero.mp (zeroFrom firstResidual firstStep
      (by norm_num [firstResidual, a, squareTriIndex, c, g]) m)
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
    exact sub_eq_zero.mp (zeroFrom secondResidual secondStep
      (by norm_num [secondResidual, a, squareTriIndex, g]) m)
