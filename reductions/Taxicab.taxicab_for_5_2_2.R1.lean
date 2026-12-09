import FormalConjectures.Wikipedia.Taxicab

open Taxicab

-- Reduction Taxicab.taxicab_for_5_2_2.R1
-- Credit: @DiscoCharlie

namespace OMA.R_Taxicab_taxicab_for_5_2_2_R1

/--
Primitive ordered Diophantine equivalence for `Taxicab(5, 2, 2)`: by well-ordering of $\mathbb{N}$,
strict monotonicity of $x \mapsto x^5$, homogeneity, and $x^5 \equiv x \pmod{30}$, existence of a
taxicab number for $(5, 2, 2)$ is equivalent to a primitive ordered solution
$0 < a < c \le d < b$ of $a^5 + b^5 = c^5 + d^5$ with $a + b \equiv c + d \pmod{30}$.
-/
def H1 : Prop :=
  (∃ x : ℕ, IsTaxicabFor 5 2 2 x) ↔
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

theorem main : H1 → H2 → type_of% @Taxicab.taxicab_for_5_2_2 :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Taxicab_taxicab_for_5_2_2_R1
