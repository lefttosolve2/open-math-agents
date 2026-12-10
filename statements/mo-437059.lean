import Mathlib

/-!
# Which simple Lie algebras admit N with sum over roots of (alpha, lambda)^4 = N (lambda, lambda)^2 ?
Source: https://mathoverflow.net/questions/437059

The asker wants the simple Lie algebras g for which there is a real N (depending only on g) with
`sum_alpha (alpha, lambda)^4 = N (lambda, lambda)^2` for every weight lambda, and asks whether the
Deligne series A1, A2, G2, D4, F4, E6, E7, E8 is exactly the list.

Roots are written in the standard Euclidean coordinates (the Weyl invariant form on weights is the
dot product up to a scalar, which does not affect the existence of N):
* `A n` (sl_(n+1)): roots `e_i - e_j` (i different from j) in R^(n+1), weights lambda with sum zero;
* `B n`: `±e_i ± e_j (i<j)` and `±e_i`;  `C n`: `±e_i ± e_j (i<j)` and `±2 e_i`;  `D n`: `±e_i ± e_j (i<j)`;
* `G2`: `±(e_i - e_j)` and `±(2 e_i - e_j - e_k)` in R^3, weights with sum zero;
* `F4`: the roots of B4 together with `(±e_0 ± e_1 ± e_2 ± e_3)/2`.

The theorem settles all four infinite classical families completely (so, by the Cartan-Killing
classification, every simple Lie algebra outside the exceptional ones): A_n admits N iff n <= 2,
B_n (n>=2) and C_n (n>=2) never do, D_n (n>=3) does iff n = 4.  It also shows that G2 and F4 admit N.
-/

namespace OMA.S_mo_437059

/-- The two signs. -/
noncomputable def pm : Finset ℝ := {1, -1}

/-- sum over the roots `±e_i ± e_j`, `i < j`, of `(alpha, lambda)^4`. -/
noncomputable def sumLong {n : ℕ} (l : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, ∑ s ∈ pm, ∑ t ∈ pm, (s * l i + t * l j) ^ 4

/-- sum over the roots `±c e_i` of `(alpha, lambda)^4`. -/
noncomputable def sumShort {n : ℕ} (c : ℝ) (l : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ s ∈ pm, (s * c * l i) ^ 4

/-- sum over the roots `e_i - e_j` (`i ≠ j`) of `(alpha, lambda)^4` (type A). -/
noncomputable def sumA {n : ℕ} (l : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (l i - l j) ^ 4

/-- sum over the 12 roots of G2 (in the plane `x+y+z=0` of R^3) of `(alpha, lambda)^4`. -/
noncomputable def sumG2 (l : Fin 3 → ℝ) : ℝ :=
  (∑ s ∈ pm, (s * (l 0 - l 1)) ^ 4) + (∑ s ∈ pm, (s * (l 0 - l 2)) ^ 4)
  + (∑ s ∈ pm, (s * (l 1 - l 2)) ^ 4)
  + (∑ s ∈ pm, (s * (2 * l 0 - l 1 - l 2)) ^ 4) + (∑ s ∈ pm, (s * (2 * l 1 - l 0 - l 2)) ^ 4)
  + (∑ s ∈ pm, (s * (2 * l 2 - l 0 - l 1)) ^ 4)

/-- sum over the 48 roots of F4 of `(alpha, lambda)^4`. -/
noncomputable def sumF4 (l : Fin 4 → ℝ) : ℝ :=
  sumLong l + sumShort 1 l +
    ∑ a ∈ pm, ∑ b ∈ pm, ∑ c ∈ pm, ∑ d ∈ pm,
      ((a * l 0 + b * l 1 + c * l 2 + d * l 3) / 2) ^ 4

/-- A root system with fourth-power sum `S` on the space of weights satisfying `P` admits `N`. -/
def Admits {m : ℕ} (S : (Fin m → ℝ) → ℝ) (P : (Fin m → ℝ) → Prop) : Prop :=
  ∃ N : ℝ, ∀ l : (Fin m → ℝ), P l → S l = N * (∑ i, l i ^ 2) ^ 2

theorem main :
    (∀ n : ℕ, 1 ≤ n → (Admits (sumA : (Fin (n + 1) → ℝ) → ℝ) (fun l => ∑ i, l i = 0) ↔ n ≤ 2)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ Admits (fun l : Fin n → ℝ => sumLong l + sumShort 1 l) (fun _ => True)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ Admits (fun l : Fin n → ℝ => sumLong l + sumShort 2 l) (fun _ => True)) ∧
    (∀ n : ℕ, 3 ≤ n → (Admits (sumLong : (Fin n → ℝ) → ℝ) (fun _ => True) ↔ n = 4)) ∧
    Admits sumG2 (fun l => ∑ i, l i = 0) ∧
    Admits sumF4 (fun _ => True) := by
  sorry

end OMA.S_mo_437059
