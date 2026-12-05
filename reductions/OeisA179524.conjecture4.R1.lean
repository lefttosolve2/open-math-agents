import FormalConjectures.OEIS.«179524»

-- Reduction OeisA179524.conjecture4.R1
-- Credit: @DiscoCharlie

/-!
# Mod-4 Congruence, Half-Range Truncation, and Small-$n$ Reduction of OEIS A179524 Conjecture 4

Proves that $a(k) \equiv 1 \pmod 4$ for every $k \in \mathbb{N}$ (which automatically forces
$\sum_{k < n} (20k + 17) a(k) \equiv n \pmod 4$), proves the half-range truncation
$a(n) = \sum_{k \le \lfloor n/2 \rfloor} (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$, and discharges
all base cases $1 \le n \le 5$.
-/

namespace OMA.R_OeisA179524_conjecture4_R1

open OeisA179524

/--
Establishes `a k ≡ 1 [ZMOD 4]` for all $k$, the half-range formula for `a`, the induced mod-$4$
congruence on the partial sum, and all base cases $1 \le n \le 5$.
-/
def H1 : Prop :=
  (∀ k : ℕ, a k ≡ 1 [ZMOD 4]) ∧
  (∀ n : ℕ, a n = ∑ k ∈ Finset.range (n / 2 + 1),
    (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ 5 →
    (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * a k))

/--
Remaining open divisibility conjecture for $n \ge 6$, supplied with `a k ≡ 1 [ZMOD 4]` and the
half-range representation of `a`.
-/
def H2 : Prop :=
  (∀ k : ℕ, a k ≡ 1 [ZMOD 4]) →
  (∀ n : ℕ, a n = ∑ k ∈ Finset.range (n / 2 + 1),
    (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2) →
  ∀ n : ℕ, 6 ≤ n → (n : ℤ) ∣ ∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * a k)

theorem main : H1 → H2 → type_of% @OeisA179524.conjecture4 := by
  intro h1 h2 n hn
  rcases le_or_gt n 5 with hle | hgt
  · exact h1.2.2 n hn hle
  · exact h2 h1.1 h1.2.1 n hgt

end OMA.R_OeisA179524_conjecture4_R1
