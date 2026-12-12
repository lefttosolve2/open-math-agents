import Mathlib

/-!
# How many separated finite-type schemes can have the same arithmetic zeta?
Source: https://mathoverflow.net/questions/392896 (user164898)
Credit: @asternberg

For a realizable Euler product the fixed counts at each prime determine
the entire closed-point inventory. For a nonempty scheme the unrestricted
class is countably infinite by thickening. For reduced representatives it
is a singleton for finite inventory and countably infinite for infinite
inventory. In the infinite case detach arbitrarily many closed points
as separate components. We check inventory inversion and invariance
under this operation, and the numerical distinction for the smooth
proper examples 𝔽ₙ (Hirzebruch surfaces). Their negative section has
square −n. Any other curve has nonnegative intersection with fibre and
negative section, hence nonnegative square.
-/
namespace OMA.S_mo_392896
def countExt (u : ℕ → ℕ) (r : ℕ) := ∑ j ∈ r.divisors, j*u j
theorem main :
    (∀ u v : ℕ → ℕ, u 0 = 0 → v 0 = 0 → (countExt u = countExt v ↔ u = v)) ∧
    (∀ (u w : ℕ → ℕ), w ≤ u → ∀ r, countExt (u-w) r + countExt w r = countExt u r) ∧
    (∀ (n a b : ℤ), 0 < n → 0 ≤ a → n*a ≤ b → 0 ≤ -n*a^2+2*a*b) ∧
    Function.Injective (fun n : ℕ => -(n:ℤ)) := by
  sorry
end OMA.S_mo_392896
