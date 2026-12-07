import Mathlib

/-!
# Quantitative form of Wielandt's theorem

Source: https://mathoverflow.net/questions/261940
Credit: @tomduenas

Wielandt (1939) proved that there exists a function `f : ℕ → ℕ` such that whenever `H` is a
subnormal subgroup of a finite group `G` with trivial centralizer `C_G(H) = 1`, one has
`|G| ≤ f(|H|)`. MathOverflow 261940 asks for quantitative upper and lower bounds on Wielandt's
function `f`, citing Pettet's (1983) super-exponential upper bound `exp(O(n log n))` and the
lower bound `f(60^n) ≥ 60^n * n!` from `A_5^n ◁ A_5^n ⋊ S_n`.

`main` states both:
1. An explicit quasipolynomial upper bound `Nat.card G ≤ wielandtBound (Nat.card H)`, where
   `wielandtStep n = n ^ (1 + Nat.log 2 n)` and `wielandtBound n = wielandtStep (wielandtStep n)`
   (asymptotically `2 ^ O((log_2 |H|)^4)`, exponentially sharpening Pettet's bound);
2. The lower bound from the post: for every `n : ℕ`, there exist a finite group `G` and a
   subnormal subgroup `H` of `G` with `C_G(H) = ⊥`, `Nat.card H = 60 ^ n`, and
   `Nat.card G = 60 ^ n * n.factorial`.
-/

namespace OMA.S_mo_261940

/-- Elementary step function `n ↦ n ^ (1 + ⌊log₂ n⌋)` bounding `|M| * |Aut M|` for a finite group
`M` of order `n`. -/
def wielandtStep (n : ℕ) : ℕ := n ^ (1 + Nat.log 2 n)

/-- Explicit quasipolynomial upper bound for Wielandt's function:
`wielandtBound n = wielandtStep (wielandtStep n)`. -/
def wielandtBound (n : ℕ) : ℕ := wielandtStep (wielandtStep n)

/-- Quantitative form of Wielandt's theorem:
1. Every finite group `G` with a subnormal subgroup `H` having trivial centralizer satisfies
   `Nat.card G ≤ wielandtBound (Nat.card H)`.
2. For every `n : ℕ`, there is a finite group `G` with a subnormal subgroup `H` having trivial
   centralizer, `Nat.card H = 60 ^ n`, and `Nat.card G = 60 ^ n * n.factorial`. -/
theorem main :
    (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      H.IsSubnormal → Subgroup.centralizer (H : Set G) = ⊥ →
      Nat.card G ≤ wielandtBound (Nat.card H)) ∧
    (∀ n : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      H.IsSubnormal ∧ Subgroup.centralizer (H : Set G) = ⊥ ∧
      Nat.card H = 60 ^ n ∧ Nat.card G = 60 ^ n * n.factorial) := by
  sorry

end OMA.S_mo_261940
