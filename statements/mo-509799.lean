import Mathlib

/-!
# MathOverflow 509799: two conditions on a bilinear form over F_2

Source: https://mathoverflow.net/questions/509799
-- Credit: @max-otc

Question (Pablo Spiga): for a positive integer `k`, let `n, m` be positive integers with `m`
roughly `log_2 n`, let `V = F_2^n`, `W = F_2^m`, and let `q : V → W` be a quadratic map with
polar form `B(v,w) = q(v+w) + q(v) + q(w)`. Consider the conditions:
1. for every subspace `U ≤ V` with `dim U ≥ n/k`, `dim (B(U,U)) ≥ m(1 - 1/k)`
   (`B(U,U)` is the span of the values `B(u,v)`, `u, v ∈ U`);
2. for every basis `v_1, ..., v_n` of `V` there are `i ≠ j` with `q(v_i + v_j) = 0`.

Is it true that for every `k` one can construct such `V, W, q` with `n` arbitrarily large?

Conventions: "`m` roughly `log_2 n`" is read as `c * log_2 n ≤ m ≤ C * log_2 n` for fixed
constants `0 < c ≤ C` (which may depend on `k`). A quadratic map is `q` with `q 0 = 0` and polar
form `B` biadditive (over `F_2` homogeneity is automatic). The claim formalized is the
affirmative answer.
-/

namespace OMA.S_mo_509799

/-- The polar form `B(v,w) = q(v+w) + q(v) + q(w)`. -/
def polar {n m : ℕ} (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (v w : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  q (v + w) + q v + q w

/-- `q` is a quadratic map: `q 0 = 0` and the polar form is biadditive
(it is symmetric, so additivity in the second variable suffices). -/
def IsQuadratic {n m : ℕ} (q : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  q 0 = 0 ∧ ∀ v w w' : Fin n → ZMod 2, polar q v (w + w') = polar q v w + polar q v w'

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ N : ℕ, ∃ n m : ℕ, N ≤ n ∧ 0 < n ∧ 0 < m ∧
          c * Real.logb 2 (n : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ C * Real.logb 2 (n : ℝ) ∧
          ∃ q : (Fin n → ZMod 2) → (Fin m → ZMod 2), IsQuadratic q ∧
            (∀ U : Submodule (ZMod 2) (Fin n → ZMod 2),
              (n : ℝ) / (k : ℝ) ≤ (Module.finrank (ZMod 2) U : ℝ) →
                (m : ℝ) * (1 - 1 / (k : ℝ)) ≤
                  (Module.finrank (ZMod 2)
                    (Submodule.span (ZMod 2)
                      (Set.image2 (polar q) (U : Set (Fin n → ZMod 2))
                        (U : Set (Fin n → ZMod 2)))) : ℝ)) ∧
            (∀ b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2),
              ∃ i j : Fin n, i ≠ j ∧ q (b i + b j) = 0) := by
  sorry

end OMA.S_mo_509799
