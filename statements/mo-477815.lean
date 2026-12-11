import Mathlib

/-!
# A system of quadratic inequations always has a solution
Source: https://mathoverflow.net/questions/477815

There are `n` unknowns `x_i > 0` and parameters `a_i > 0`. The quantity `s_i` is one of
`a_i (x_i - x_j x_k)`, `a_i (x_i - x_j)`, `a_i (x_i ^ 2 - x_j)` with `j, k` different from `i`
(`j = k` allowed). For each `i` the inequality is: the sum of the `s_m` in which `x_i` appears
negatively (counted with multiplicity, so `2 s_m` when `x_i ^ 2` is subtracted) is strictly larger
than `s_i`, resp. `2 s_i` when `s_i` contains `x_i ^ 2`.
The graph with the edges `i -> j` (and `i -> k`) is assumed strongly connected, and the inequalities
are assumed consistent when the `s_i` are treated as free positive reals.

The claim answers the question affirmatively: there is always a choice of positive `x_1, ..., x_n`
with all `s_i > 0` and all inequalities satisfied.
-/

namespace OMA.S_mo_477815

/-- The three allowed shapes of the equation defining `s_i`. -/
inductive Eqn (n : ℕ) where
  | prod (j k : Fin n)
  | lin (j : Fin n)
  | sq (j : Fin n)

/-- The variables that are subtracted (with multiplicity). -/
def Eqn.subVars {n : ℕ} : Eqn n → List (Fin n)
  | .prod j k => [j, k]
  | .lin j => [j]
  | .sq j => [j]

/-- The factor `2` that is used when `x_i ^ 2` appears in the equation of `s_i`. -/
def Eqn.coef {n : ℕ} : Eqn n → ℝ
  | .prod _ _ => 1
  | .lin _ => 1
  | .sq _ => 2

/-- `s_i / a_i`, with `xi` the value of `x_i`. -/
def Eqn.val {n : ℕ} : Eqn n → ℝ → (Fin n → ℝ) → ℝ
  | .prod j k, xi, x => xi - x j * x k
  | .lin j, xi, x => xi - x j
  | .sq j, xi, x => xi ^ 2 - x j

theorem main : ∀ (n : ℕ) (e : Fin n → Eqn n) (a : Fin n → ℝ), (∀ i, 0 < a i) →
    (∀ i, i ∉ (e i).subVars) →
    (∀ i m, Relation.ReflTransGen (fun u v => v ∈ (e u).subVars) i m) →
    (∃ s : Fin n → ℝ, (∀ i, 0 < s i) ∧
      ∀ i, (e i).coef * s i < ∑ m, (((e m).subVars.count i : ℕ) : ℝ) * s m) →
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < a i * (e i).val (x i) x) ∧
      ∀ i, (e i).coef * (a i * (e i).val (x i) x) <
        ∑ m, (((e m).subVars.count i : ℕ) : ℝ) * (a m * (e m).val (x m) x) := by
  sorry

end OMA.S_mo_477815
