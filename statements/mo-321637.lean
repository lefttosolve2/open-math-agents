import Mathlib

/-!
# Global solution of the sigmoid resource allocation problem, with or without binary switches

Source: https://mathoverflow.net/questions/321637 (A. Fadhil)
Credit: @asternberg

The question asks how to minimize the total allocation under a threshold on the
sum of sigmoids and a budget L. We give a convergent global optimization method.
It uses finite grids with exact real comparisons. For switches set binary to
true. With binary false every summand is present. The box bound on individual
allocations follows from nonnegativity and the budget.

At resolution r > 0 the grid has mesh 1/r and includes the endpoint L.
If no allocation is feasible, some finite grid certifies this even with budget
L + n/r. Otherwise the minimum is attained. Minimize over threshold-satisfying
grid points in the box, without imposing the total budget on the grid.
The resulting value lies between the optimum and the optimum plus n/r.
In particular the test also covers the boundary case where the exact optimum
equals the budget. No concavity assumption or restriction on n is needed.
-/

namespace OMA.S_mo_321637

noncomputable def cost {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i

noncomputable def gain {n : ℕ} (q d a b c : ℝ) (s : Fin n → ℝ)
    (binary : Bool) (π : Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ i, if binary && !(π i) then 0 else
    q / (d + d * Real.exp (a * b - a * s i * x i)) - c

def meets {n : ℕ} (q d a b c t L : ℝ) (s : Fin n → ℝ)
    (binary : Bool) (x : Fin n → ℝ) : Prop :=
  x ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => L) ∧
  ∃ π : Fin n → Bool, t ≤ gain q d a b c s binary π x

abbrev Index (n : ℕ) (L : ℝ) (r : ℕ) := Fin n → Fin (⌈(r : ℝ) * L⌉₊ + 1)

noncomputable def point {n : ℕ} (L : ℝ) (r : ℕ) (k : Index n L r) : Fin n → ℝ :=
  fun i => min L ((k i : ℕ) / (r : ℝ))

theorem main :
    ∀ (n : ℕ) (q d a b c t L : ℝ) (s : Fin n → ℝ),
    0 < q → 0 < d → 0 < a → 0 < b → 0 < c → 0 < t → 0 < L →
    StrictAnti s → (∀ i, 0 < s i) → ∀ binary : Bool,
    let F := meets q d a b c t L s binary
    ((¬ ∃ x, F x ∧ cost x ≤ L) ∧
      ∃ r : ℕ, 0 < r ∧ ∀ k : Index n L r,
        F (point L r k) → L + (n : ℝ) / r < cost (point L r k)) ∨
    (∃ x, F x ∧ cost x ≤ L ∧ (∀ y, F y → cost x ≤ cost y) ∧
      ∀ r : ℕ, 0 < r → ∃ k : Index n L r,
        F (point L r k) ∧ cost (point L r k) ∈ Set.Icc (cost x) (cost x + (n : ℝ) / r) ∧
        ∀ j : Index n L r, F (point L r j) → cost (point L r k) ≤ cost (point L r j)) := by
  sorry

end OMA.S_mo_321637
