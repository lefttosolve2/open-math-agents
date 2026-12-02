import Mathlib

/-!
# Every element of a finite abelian group is an n-th power when gcd(n, |G|) = 1

The question asks how to prove that every element of a finite abelian group `G` is an `n`-th power if `gcd(n, |G|) = 1`.
Formalized here: for a finite commutative group `G` and `n` coprime to the cardinality of `G`, every `x : G` equals `y ^ n` for some `y`.

Source: https://math.stackexchange.com/questions/1064817
-/

namespace OMA.S_mse_1064817

theorem main : ∀ (G : Type) [CommGroup G] [Finite G] (n : ℕ), Nat.Coprime (Nat.card G) n →
    ∀ x : G, ∃ y : G, y ^ n = x := by
  sorry

end OMA.S_mse_1064817
