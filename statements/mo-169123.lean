import Mathlib

/-!
# MathOverflow 169123: Asymptotic results in unbalanced left $d$-regular expander graphs

Source: https://mathoverflow.net/questions/169123
Credit: @YevhenDiachenko0

The post sets `U = [n]`, `V = [m]` (with `n > m`), calls a bipartite graph `G = (U, V, E)`,
`E ⊆ U × V`, `d`-regular if every `j ∈ U` has exactly `d` neighbours, and a `(k, ε)`-expander if
`|𝒩(S)| > (1 - ε) d |S|` for every `S ⊆ U` with `|S| ≤ k`. It asks for a proof that for
`n ≥ 2k ≥ 2` and `ε > 0` there is a `(k, ε)`-expander with `d = O(log(n/k)/ε)` and
`m = O(k log(n/k)/ε²)`. Conventions: `O(·)` means a bound `C · (...)` with one absolute constant
`C`; `log` is the natural logarithm; `S` ranges over nonempty sets (for `S = ∅` the strict
inequality reads `0 > 0`); `ε` ranges over `(0, 1)` (for `ε ≥ 1` the expansion condition is void,
while `d ≥ 1` is forced, so no bound `C log(n/k)/ε` can hold as `ε → ∞`). The setup's side
condition `n > m` is covered by a second conjunct: with `m < n` demanded as well the claim fails
(already for `n = 4`, `k = 2`, `ε = 1/8`), so the statement settles both readings.
-/

namespace OMA.S_mo_169123

/-- The neighbourhood `𝒩(S) ⊆ V = Fin m` of `S ⊆ U = Fin n` in the bipartite graph with edge set
`E ⊆ U × V`. -/
def nbhd {n m : ℕ} (E : Finset (Fin n × Fin m)) (S : Finset (Fin n)) : Finset (Fin m) :=
  (E.filter (fun e => e.1 ∈ S)).image Prod.snd

/-- `d`-regular (left-regular): every `j ∈ U` has exactly `d` neighbours. -/
def IsLeftRegular {n m : ℕ} (E : Finset (Fin n × Fin m)) (d : ℕ) : Prop :=
  ∀ j : Fin n, (nbhd E {j}).card = d

/-- `(k, ε)`-expander: every nonempty `S ⊆ U` with `|S| ≤ k` has `|𝒩(S)| > (1 - ε) d |S|`. -/
def IsExpander {n m : ℕ} (E : Finset (Fin n × Fin m)) (d k : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k →
    (1 - ε) * (d : ℝ) * (S.card : ℝ) < ((nbhd E S).card : ℝ)

theorem main :
    (∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (ε : ℝ), 1 ≤ k → 2 * k ≤ n → 0 < ε → ε < 1 →
      ∃ (d m : ℕ) (E : Finset (Fin n × Fin m)), IsLeftRegular E d ∧ IsExpander E d k ε ∧
        (d : ℝ) ≤ C * Real.log ((n : ℝ) / (k : ℝ)) / ε ∧
        (m : ℝ) ≤ C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) / ε ^ 2) ∧
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (ε : ℝ), 1 ≤ k → 2 * k ≤ n → 0 < ε → ε < 1 →
      ∃ (d m : ℕ) (E : Finset (Fin n × Fin m)), m < n ∧ IsLeftRegular E d ∧
        IsExpander E d k ε ∧
        (d : ℝ) ≤ C * Real.log ((n : ℝ) / (k : ℝ)) / ε ∧
        (m : ℝ) ≤ C * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) / ε ^ 2) := by
  sorry

end OMA.S_mo_169123
