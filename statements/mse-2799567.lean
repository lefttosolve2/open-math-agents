import Mathlib

/-!
# If AB = A + B and λ is an eigenvalue of B, then λ/(λ − 1) is an eigenvalue of A

The question: given square matrices with `AB = A + B` and `1` not in the spectrum of `A` or `B`, and `λ` an eigenvalue of `B`, show that `λ/(λ − 1)` is an eigenvalue of `A`. Complex matrices of any size `n`; the statement takes an eigenvector `v ≠ 0` with `Bv = λv` and shows `λ ≠ 1` and `Av = (λ/(λ − 1))v`. The hypothesis `1 ∉ σ(A) ∪ σ(B)` is not needed: `ABv = Av + Bv` gives `λAv = Av + λv`; `λ = 1` would force `v = 0`, and otherwise `(λ − 1)Av = λv`.

Source: https://math.stackexchange.com/questions/2799567
-/

namespace OMA.S_mse_2799567

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) (v : Fin n → ℂ), A * B = A + B → v ≠ 0 → B.mulVec v = l • v → l ≠ 1 ∧ A.mulVec v = (l / (l - 1)) • v := by
  sorry

end OMA.S_mse_2799567
