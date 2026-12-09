import FormalConjectures.Wikipedia.Taxicab

open Taxicab

-- Reduction Taxicab.taxicab_for_5_2_n.R1
-- Credit: @DiscoCharlie

namespace OMA.R_Taxicab_taxicab_for_5_2_n_R1

/--
Equivalence reducing the existence of a generalized taxicab number for $k = 5$, $m = 2$, and
some $n \ge 2$ to the exact $n = 2$ primitive ordered Diophantine equation with the mod-$30$
congruence $a + b \equiv c + d \pmod{30}$.
-/
def H1 : Prop :=
  (∃ n : ℕ, n ≥ 2 ∧ (∃ x : ℕ, IsTaxicabFor 5 2 n x)) ↔
  (∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c ≤ d ∧ d < b ∧
    a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 ∧
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 ∧
    a + b ≡ c + d [MOD 30])

/--
Remaining open Diophantine conjecture: there exist positive integers $0 < a < c \le d < b$ with
$\gcd(a, b, c, d) = 1$, $a + b \equiv c + d \pmod{30}$, and $a^5 + b^5 = c^5 + d^5$.
-/
def H2 : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c ≤ d ∧ d < b ∧
    a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 ∧
    Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 ∧
    a + b ≡ c + d [MOD 30]

theorem main : H1 → H2 → type_of% @Taxicab.taxicab_for_5_2_n :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Taxicab_taxicab_for_5_2_n_R1
