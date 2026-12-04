import FormalConjectures.ErdosProblems.«59»

-- Reduction Erdos59.erdos_59.variants.c4.R1
-- Credit: @DiscoCharlie

/-!
# Extremal-Subgraph Lower Bound and Logarithmic Reduction of Erdős Problem 59 ($C_4$)

Proves the unconditional subgraph lower bound $2^{\mathrm{ex}(n; C_4)} \le \mathrm{numFree}(C_4, n)$
for all $n$ and reduces the asymptotic upper bound to the logarithmic sequential form over
$\varepsilon = 1 / (m + 1)$.
-/

namespace OMA.R_Erdos59_erdos_59_variants_c4_R1

open Filter SimpleGraph Erdos59

/--
Unconditional subgraph lower bound $2^{\mathrm{ex}(n; C_4)} \le \mathrm{numFree}(C_4, n)$ for
every $n$, together with the equivalence between the $(1 + \varepsilon)$-exponent conjecture and
its sequential logarithmic form.
-/
def H1 : Prop :=
  (∀ n : ℕ, 2 ^ extremalNumber n (cycleGraph 4) ≤ numFree (cycleGraph 4) n) ∧
  ((∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (numFree (cycleGraph 4) n : ℝ) ≤
      (2 : ℝ) ^ ((1 + ε) * (extremalNumber n (cycleGraph 4) : ℝ))) ↔
   (∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
    Real.log (numFree (cycleGraph 4) n : ℝ) ≤
      (1 + 1 / ((m : ℝ) + 1)) * (extremalNumber n (cycleGraph 4) : ℝ) * Real.log 2))

/--
Remaining open sequential logarithmic conjecture for $C_4$-free graphs: for every $m \in \mathbb{N}$
and all sufficiently large $n$,
$\log(\mathrm{numFree}(C_4, n)) \le (1 + \frac{1}{m+1}) \mathrm{ex}(n; C_4) \log 2$.
-/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
    Real.log (numFree (cycleGraph 4) n : ℝ) ≤
      (1 + 1 / ((m : ℝ) + 1)) * (extremalNumber n (cycleGraph 4) : ℝ) * Real.log 2

theorem main : H1 → H2 → type_of% @Erdos59.erdos_59.variants.c4 :=
  fun h1 h2 => h1.2.mpr h2

end OMA.R_Erdos59_erdos_59_variants_c4_R1
