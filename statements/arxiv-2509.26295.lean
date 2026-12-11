import Mathlib

/-!
# Formal gauge for a connection with nilpotent residue

Shaoyun Bai, Daniel Pomerleano and Paul Seidel,
*P-adic Gamma classes and overconvergent Frobenius structures for
quantum connections*, Lemma 3.1(i).
https://arxiv.org/abs/2509.26295

A matrix connection with nilpotent residue has a unique formal gauge
with constant term the identity that intertwines it with the pole
connection. The positive-degree coefficient equations are (3.6);
the degree-zero equation is automatic from the normalization.
The coefficient field can be any field of characteristic zero.
-/

namespace OMA.S_arxiv_2509_26295

open scoped BigOperators

theorem main :
    ∀ {K : Type*} [Field K] [CharZero K] (d : ℕ)
      (A : ℕ → Matrix (Fin d) (Fin d) K), IsNilpotent (A 0) →
      ∃! P : ℕ → Matrix (Fin d) (Fin d) K,
        P 0 = 1 ∧ ∀ m : ℕ, 0 < m →
          (m : K) • P m + (A 0 * P m - P m * A 0) =
            -∑ i : Fin m, A (m - (i : ℕ)) * P i := by
  sorry

end OMA.S_arxiv_2509_26295
