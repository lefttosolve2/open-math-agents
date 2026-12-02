import Mathlib

/-!
# Same powers of p dividing is an equivalence relation

The question asks whether, for a prime `p`, the relation `x ~ y` iff `p^n ∣ x ↔ p^n ∣ y` for all `n`, is an equivalence relation on `ℕ`.
Formalized here: for prime `p`, the relation `fun x y => ∀ n, p ^ n ∣ x ↔ p ^ n ∣ y` is an `Equivalence` on `ℕ`.

Source: https://math.stackexchange.com/questions/152943
-/

namespace OMA.S_mse_152943

theorem main : ∀ p : ℕ, p.Prime → Equivalence (fun x y : ℕ => ∀ n : ℕ, p ^ n ∣ x ↔ p ^ n ∣ y) := by
  sorry

end OMA.S_mse_152943
