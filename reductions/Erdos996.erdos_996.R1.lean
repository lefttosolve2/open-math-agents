import FormalConjectures.ErdosProblems.«996»

-- Reduction Erdos996.erdos_996.R1
-- Credit: @DiscoCharlie

/-!
# Integer-Exponent Monotonicity Reduction of Erdős Problem 996 (Lacunary Strong Law)

Uses the eventual monotonicity $1 / (\log\log\log k)^m \le 1 / (\log\log\log k)^C$ for
$m = \lceil C \rceil + 1$ to reduce the existential real exponent $C > 0$ equivalently to a
positive integer exponent $m \ge 1$.
-/

namespace OMA.R_Erdos996_erdos_996_R1

open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real Erdos996

/--
Exact equivalence replacing the existential real exponent $C > 0$ in Erdős Problem 996 by a
positive integer exponent $m \ge 1$.
-/
def H1 : Prop :=
  (∃ (C : ℝ), 0 < C ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
      (fun k => 1 / (log (log (log k))) ^ C) →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
      (𝓝 (∫ t, f t ∂haarAddCircle))) ↔
  (∃ (m : ℕ), 1 ≤ m ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
      (fun k => 1 / (log (log (log k))) ^ (m : ℝ)) →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
      (𝓝 (∫ t, f t ∂haarAddCircle)))

/--
Remaining open Erdős 996 conjecture with an integer exponent $m \ge 1$.
-/
def H2 : Prop :=
  ∃ (m : ℕ), 1 ≤ m ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
      (fun k => 1 / (log (log (log k))) ^ (m : ℝ)) →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
      (𝓝 (∫ t, f t ∂haarAddCircle))

theorem main : H1 → H2 → type_of% @Erdos996.erdos_996 :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos996_erdos_996_R1
