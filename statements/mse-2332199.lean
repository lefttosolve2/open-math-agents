import Mathlib

/-!
# If AB² = BA and A⁴ = 1, then B¹⁶ = B

The question: if the matrices `A`, `B` satisfy `AB² = BA` and `A⁴ = I`, find `B¹⁶`. Stated in any monoid (matrices included): `B¹⁶ = B`. Since `A` is invertible with inverse `A³`, `B = AB²A³`, so each `X ∈ {B, B², B⁴, B⁸}` satisfies `X = AX²A³`; chaining the four steps gives `B = A⁴B¹⁶(A³)⁴ = B¹⁶`.

Source: https://math.stackexchange.com/questions/2332199
-/

namespace OMA.S_mse_2332199

theorem main : ∀ (M : Type) [Monoid M] (A B : M), A * B ^ 2 = B * A → A ^ 4 = 1 → B ^ 16 = B := by
  sorry

end OMA.S_mse_2332199
