import Mathlib

/-!
# If x has odd order n, then xⁱ ≠ x⁻ⁱ for 1 ≤ i ≤ n − 1

The question: let `G` be a group and `x ∈ G` with `|x| = n ∈ ℕ`; prove that if `n` is odd, then `xⁱ ≠ x⁻ⁱ` for all `i = 1, …, n − 1`. Here `x⁻ⁱ` is written `(xⁱ)⁻¹`. If `xⁱ = x⁻ⁱ`, then `x²ⁱ = 1`, so `n ∣ 2i`; as `n` is odd, `n ∣ i`, impossible for `0 < i < n`.

Source: https://math.stackexchange.com/questions/2122042
-/

namespace OMA.S_mse_2122042

theorem main : ∀ (G : Type) [Group G] (x : G) (i : ℕ), Odd (orderOf x) → 1 ≤ i → i < orderOf x → x ^ i ≠ (x ^ i)⁻¹ := by
  sorry

end OMA.S_mse_2122042
