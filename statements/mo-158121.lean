import Mathlib

/-!
# MathOverflow 158121: three notions of rank over (semi-)rings

Source: https://mathoverflow.net/questions/158121
-- Credit: @max-otc

For an `m`-by-`n` matrix `M`:
* `rk(M)` is the least `k` such that `M = P Q` with `P` of size `m × k` and `Q` of size `k × n`.
* `rrk_+(M)` (resp. `crk_+(M)`) is the maximum number of linearly independent rows (resp. columns).
* A set `S` of vectors is linearly independent if for every `u ∈ S` there is no nonzero `k`
  such that `k u` is a linear combination of the vectors in `S \ {u}`.

Claim (Manos' answer), refuted by Fernando Martin's comment: over the ring `ℤ`, the `1 × 2`
matrix `M = [2 3]` has `rk(M) = 1 = rrk_+(M)` but `crk_+(M) = 2`. Here the columns `2` and `3`
are claimed to be linearly independent, although `3 • 2 = 2 • 3`.

Conventions: rows and columns are viewed as the sets of vectors in `Fin d → R`; independence is
for finite sets of vectors, and the maximum is `sSup` of the sizes of independent finite sets.
-/

namespace OMA.S_mo_158121

open Classical in
/-- A finite set `S` of vectors is linearly independent: for every `u ∈ S` there is no nonzero
`k` with `k • u` a linear combination of the vectors in `S \ {u}`. -/
def LinIndepSet {R : Type*} [CommSemiring R] {d : ℕ} (S : Finset (Fin d → R)) : Prop :=
  ∀ u ∈ S, ∀ k : R, k ≠ 0 →
    ¬ ∃ c : (Fin d → R) → R, k • u = ∑ v ∈ S.filter (fun v => v ≠ u), c v • v

/-- The maximum number of linearly independent vectors drawn from `V`. -/
noncomputable def maxIndep {R : Type*} [CommSemiring R] {d : ℕ} (V : Set (Fin d → R)) : ℕ :=
  sSup {s : ℕ | ∃ S : Finset (Fin d → R), (↑S : Set (Fin d → R)) ⊆ V ∧ LinIndepSet S ∧ S.card = s}

/-- `rk(M)`: the least `k` with `M = P Q`, `P : m × k`, `Q : k × n`. -/
noncomputable def rk {R : Type*} [CommSemiring R] {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) : ℕ :=
  sInf {k : ℕ | ∃ (P : Matrix (Fin m) (Fin k) R) (Q : Matrix (Fin k) (Fin n) R), M = P * Q}

/-- `rrk_+(M)`: the maximum number of linearly independent rows. -/
noncomputable def rrkPlus {R : Type*} [CommSemiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) : ℕ :=
  maxIndep (Set.range fun i : Fin m => fun j : Fin n => M i j)

/-- `crk_+(M)`: the maximum number of linearly independent columns. -/
noncomputable def crkPlus {R : Type*} [CommSemiring R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) : ℕ :=
  maxIndep (Set.range fun j : Fin n => fun i : Fin m => M i j)

theorem main :
    rk (!![(2 : ℤ), 3] : Matrix (Fin 1) (Fin 2) ℤ) = 1 ∧
    rrkPlus (!![(2 : ℤ), 3] : Matrix (Fin 1) (Fin 2) ℤ) = 1 ∧
    crkPlus (!![(2 : ℤ), 3] : Matrix (Fin 1) (Fin 2) ℤ) = 2 := by
  sorry

end OMA.S_mo_158121
