import Mathlib

/-!
# In GF(q) with q odd, a primitive element a satisfies a^{(q−1)/2} = −1

The question: in `F = GF(q)` with `q` a power of an odd prime, and `a` a primitive element, show `a^{(q−1)/2} = −1`. Primitive is stated as `orderOf a = q − 1`; `q` odd is the hypothesis on `|F|`. `(a^{(q−1)/2})² = a^{q−1} = 1`, so `a^{(q−1)/2} = ±1`, and `+1` would make the order divide `(q − 1)/2`.

Source: https://math.stackexchange.com/questions/2444904
-/

namespace OMA.S_mse_2444904

theorem main : ∀ (F : Type) [Field F] [Fintype F] (a : F), Odd (Fintype.card F) → orderOf a = Fintype.card F - 1 → a ^ ((Fintype.card F - 1) / 2) = -1 := by
  sorry

end OMA.S_mse_2444904
