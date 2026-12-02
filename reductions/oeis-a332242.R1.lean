import OMAStatements.S_oeis_a332242
import Mathlib

/-!
Reduction for OEIS A332242: `k!` has exactly `k` nonzero decimal digits only for
`k` in `{1, 48, 49, 53, 54, 57}`.

The target splits into two independent pieces:

* `H1` is the finite range `1 <= k <= 57`, where every case is a bounded
  computation of `Nat.digits 10 (k!)`;
* `H2` is the tail `57 < k`, which is the open part of the conjecture
  (the OEIS entry only reports a computational verification up to `10 ^ 5`).

Neither piece is proved here; `main` shows they imply the exact target.
-/

open OMA.S_oeis_a332242

namespace OMA.R_oeis_a332242_R1

/-- The classification on the bounded range `1 <= k <= 57`, decidable by
computing `nonzeroDigits (k!)` for the `57` values of `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ∈ Finset.Icc 1 57 →
    (nonzeroDigits k.factorial = k ↔ k ∈ ({1, 48, 49, 53, 54, 57} : Finset ℕ))

/-- The tail statement `57 < k`: no large `k` has exactly `k` nonzero digits in
`k!`. This is the open part of the conjecture. -/
def H2 : Prop :=
  ∀ k : ℕ, 57 < k → nonzeroDigits k.factorial ≠ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332242.main := by
  intro h1 h2 k hk
  have hsub : ({1, 48, 49, 53, 54, 57} : Finset ℕ) ⊆ Finset.Icc 1 57 := by
    decide
  constructor
  · intro h
    by_cases hle : k ≤ 57
    · exact (h1 k (Finset.mem_Icc.mpr ⟨hk, hle⟩)).1 h
    · exact absurd h (h2 k (by omega))
  · intro hmem
    have hle : k ≤ 57 := (Finset.mem_Icc.mp (hsub hmem)).2
    exact (h1 k (Finset.mem_Icc.mpr ⟨hk, hle⟩)).2 hmem

end OMA.R_oeis_a332242_R1
