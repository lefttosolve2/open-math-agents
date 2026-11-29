import OMAStatements.S_oeis_a360822
import Mathlib

/-!
# Reduction `oeis-a360822.R1` of A360822

`IsTerm n` says that `n ^ 2` has at most two decimal digits below eight. Branicky's conjecture is
that there are exactly `72` such `n`, the largest being `940206833`.

The search for the conjecture has two independent halves, and this file splits it along them.

* `H1` is the unbounded half: no term exceeds `940206833`. This is where the digit structure has to be
  used, since the terms have to be excluded for numbers of arbitrarily many digits (Branicky's
  remark: no term above `940206833` has fewer than `17` digits, so the remaining range is large).
* `H2` is the bounded half: up to `940206833` the terms are exactly `72` in number, and `940206833`
  is one of them. This is a finite verification, independent of the argument needed for `H1`.

`main` derives the statement from them: by `H1` the full term set is the truncation at
`940206833`, which has `72` elements by `H2`, and `940206833` is its greatest element.
-/

-- Credit: @trevthom

namespace OMA.R_oeis_a360822_R1

open OMA.S_oeis_a360822

/-- No term of `A360822` exceeds `940206833`. -/
def H1 : Prop := ∀ n : ℕ, IsTerm n → n ≤ 940206833

/-- Up to `940206833` there are exactly `72` terms, and `940206833` is one of them. -/
def H2 : Prop :=
  Set.ncard {n : ℕ | IsTerm n ∧ n ≤ 940206833} = 72 ∧ IsTerm 940206833

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360822.main := by
  rintro h1 ⟨hcard, htop⟩
  have hset : {n : ℕ | IsTerm n} = {n : ℕ | IsTerm n ∧ n ≤ 940206833} := by
    ext n
    exact ⟨fun h => ⟨h, h1 n h⟩, fun h => h.1⟩
  refine ⟨?_, ?_⟩
  · rw [hset]
    exact hcard
  · exact ⟨htop, fun b hb => h1 b hb⟩

end OMA.R_oeis_a360822_R1
