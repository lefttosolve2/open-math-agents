import Mathlib

/-!
# Profiles of very high dimensional functions

Source: https://mathoverflow.net/questions/304136
Credit: @marcusbuffett

A random quadratic landscape gives a model for the proposed Hessian
sign argument. Independently choose each diagonal sign with equal
probability. Off-diagonal coefficients can be arbitrary and can
depend on the signs. The origin is a critical point in every outcome,
and at most one of the 2^n equally likely outcomes makes it a local
minimum.
-/

open scoped BigOperators

namespace OMA.S_mo_304136

noncomputable def landscape {n : ℕ} (a : Fin n → Fin n → ℝ)
    (s : Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (if i = j then (if s i then 1 else -1) else a i j) * x i * x j

theorem main : ∀ (n : ℕ) (a : (Fin n → Bool) → Fin n → Fin n → ℝ),
    (∀ s, HasFDerivAt (𝕜 := ℝ) (landscape (a s) s) 0 0) ∧
    ({s : Fin n → Bool | IsLocalMin (landscape (a s) s) 0} : Set (Fin n → Bool)).ncard ≤ 1 ∧
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  sorry

end OMA.S_mo_304136
