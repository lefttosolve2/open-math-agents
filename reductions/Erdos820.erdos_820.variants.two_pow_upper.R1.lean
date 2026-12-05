import FormalConjectures.ErdosProblems.«820»

open Filter Erdos820

-- Reduction Erdos820.erdos_820.variants.two_pow_upper.R1
-- Credit: @DiscoCharlie

namespace OMA.R_Erdos820_erdos_820_variants_two_pow_upper_R1

/--
Explicit witness equivalence for `K n` in Erdős Problem 820: for every $n \ge 2$, the infimum
$K(n)$ is attained in the window $3 \le K(n) \le 2^n - 1$, reducing the asymptotic upper-bound
conjecture directly to the existence of a coprime witness $k \in [3, 2^n - 1]$ below the
subexponential threshold $\exp(n^{(c+\varepsilon)/\log\log n})$.
-/
def H1 : Prop :=
  (∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (K n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ))))) ↔
  (∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 2 ^ n - 1 ∧
      (k : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) ∧
      Nat.Coprime (k ^ n - 1) (2 ^ n - 1))

/--
Remaining open conjecture: there exists $c > 0$ such that for every $\varepsilon > 0$ and all
sufficiently large $n$, some $k \in [3, 2^n - 1]$ satisfies
$k < \exp(n^{(c+\varepsilon)/\log\log n})$ and $\gcd(k^n - 1, 2^n - 1) = 1$.
-/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 2 ^ n - 1 ∧
      (k : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) ∧
      Nat.Coprime (k ^ n - 1) (2 ^ n - 1)

theorem main : H1 → H2 → type_of% @Erdos820.erdos_820.variants.two_pow_upper :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos820_erdos_820_variants_two_pow_upper_R1
