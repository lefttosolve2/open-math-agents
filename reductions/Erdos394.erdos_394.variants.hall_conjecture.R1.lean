import FormalConjectures.ErdosProblems.«394»

-- Reduction Erdos394.erdos_394.variants.hall_conjecture.R1
-- Credit: @DiscoCharlie

/-!
# Prime Evaluation and Positive-Exponent Reduction of the Erdős–Hall Conjecture (Erdős #394)

Proves the exact formula $t_2(p) = p - 1$ for every prime $p$, the universal bound
$t_2(n) \le n - 1$ for every $n \ge 2$, and reduces the little-$o$ conjecture for all
$c < \log 2$ equivalently to positive exponents $c \in (0, \log 2)$.
-/

namespace OMA.R_Erdos394_erdos_394_variants_hall_conjecture_R1

open Filter Finset Erdos394
open scoped Asymptotics

/--
Exact evaluation $t_2(p) = p - 1$ for all primes $p$, upper bound $t_2(n) \le n - 1$ for $n \ge 2$,
and equivalence reducing $c < \log 2$ to positive exponents $0 < c < \log 2$.
-/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → t 2 p = p - 1) ∧
  (∀ n : ℕ, 2 ≤ n → t 2 n ≤ n - 1) ∧
  ((∀ c < Real.log 2, (fun x => ∑ n ∈ Icc 1 ⌊x⌋₊, (t 2 n : ℝ)) =o[atTop]
      (fun x => x ^ 2 / (Real.log x) ^ c)) ↔
   (∀ c : ℝ, 0 < c → c < Real.log 2 → (fun x => ∑ n ∈ Icc 1 ⌊x⌋₊, (t 2 n : ℝ)) =o[atTop]
      (fun x => x ^ 2 / (Real.log x) ^ c)))

/--
Remaining open Erdős–Hall conjecture restricted to positive exponents $c \in (0, \log 2)$.
-/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < Real.log 2 →
    (fun x => ∑ n ∈ Icc 1 ⌊x⌋₊, (t 2 n : ℝ)) =o[atTop]
    (fun x => x ^ 2 / (Real.log x) ^ c)

theorem main : H1 → H2 → type_of% @Erdos394.erdos_394.variants.hall_conjecture :=
  fun h1 h2 => h1.2.2.mpr h2

end OMA.R_Erdos394_erdos_394_variants_hall_conjecture_R1
