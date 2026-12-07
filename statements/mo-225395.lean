import Mathlib

/-!
# Existence or construction of a sequence of orthogonal matrices with three properties

Source: https://mathoverflow.net/questions/225395
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_225395

open Matrix

/-- The integer part `[x]` used in the source. -/
noncomputable def integralPart (x : ℝ) : ℕ := Nat.floor x

/-- The lower-right block whose row norms are controlled in the second property. -/
noncomputable def lowerRightNorm (m : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) (r : ℕ)
    (i : Fin m) : ℝ :=
  ∑ j : Fin m, if r ≤ j.1 then T i j ^ 2 else 0

/-- A submatrix selected from the first `r` rows of the last `m-r` columns. -/
def firstBlock (m : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) (r b : ℕ)
    (hr : r ≤ m)
    (rows : Fin b → Fin r) : Matrix (Fin b) (Fin m) ℝ :=
  fun i j => if r ≤ j.1 then
    T ⟨(rows i).1, lt_of_lt_of_le (rows i).2 hr⟩ j
  else 0

/-- A submatrix selected from the last `m-r` rows of the last `m-r` columns. -/
def lastBlock (m : ℕ) (T : Matrix (Fin m) (Fin m) ℝ) (r b : ℕ)
    (rows : Fin b → Fin m) : Matrix (Fin b) (Fin m) ℝ :=
  fun i j => if r ≤ j.1 then T (rows i) j else 0

/-- The source's three matrix requirements for a fixed `m`. -/
def HasRequiredMatrix (ε α β : ℝ) (m : ℕ) : Prop :=
  ∃ T : Matrix (Fin m) (Fin m) ℝ,
    T.transpose * T = 1 ∧
    (∀ i j : Fin m, i ≤ j → T i j ≠ 0) ∧
    ∃ (r b : ℕ) (hr : r ≤ m),
      r = integralPart (α * (m : ℝ)) ∧
      b = integralPart (β * (m : ℝ)) ∧
      (∀ i : Fin m, r ≤ i.1 →
        ε ≤ lowerRightNorm m T r i ∧ lowerRightNorm m T r i ≤ 1 - ε) ∧
      (∀ rowsG : Fin b → Fin r,
        ∀ rowsH : Fin b → Fin m,
          Function.Injective rowsG →
          Function.Injective rowsH →
          (∀ i, r ≤ (rowsH i).1) →
            firstBlock m T r b hr rowsG ≠ lastBlock m T r b rowsH ∧
            firstBlock m T r b hr rowsG ≠ -lastBlock m T r b rowsH)

theorem main :
    ∀ ε α β : ℝ,
      0 < ε → ε < 1 →
      0 < α → α < 1 →
      0 < β → β < α →
      ∃ M : ℕ, ∀ m : ℕ,
        M ≤ m → 8 ≤ m → Even m → HasRequiredMatrix ε α β m := by
  sorry

end OMA.S_mo_225395

