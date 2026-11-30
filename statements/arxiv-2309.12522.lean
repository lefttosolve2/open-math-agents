import Mathlib

/-!
# The second numerical bound for Casagrande–Druel varieties

Ivan Cheltsov, Tiago Duarte Guerreiro, Kento Fujita, Igor Krylov, and
Jesus Martinez-Garcia, *K-stability of Casagrande-Druel varieties*, Lemma 3.14.
https://arxiv.org/abs/2309.12522

For the projective-space application, the dimension and the degree obey
the inequalities in Section 3.3. With their ratio as the parameter, the
second entry of the minimum in Theorem 1.10 is strictly greater than one.
-/

namespace OMA.S_arxiv_2309_12522

theorem main : ∀ n r : ℕ, 1 < (n : ℚ) / 2 → (n : ℚ) / 2 < r → r < n →
    let a : ℚ := (n : ℚ) / r
    1 < ((n + 1 : ℚ) * (a ^ n - (a - 1) ^ n)) /
      (((n : ℚ) + 1 - a) * a ^ n + (a - 1) ^ (n + 1)) := by
  sorry

end OMA.S_arxiv_2309_12522
