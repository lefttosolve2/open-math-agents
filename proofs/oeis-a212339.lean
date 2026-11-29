import OMAStatements.S_oeis_a212339
import Mathlib.Tactic.Ring

/-!
Proof of the rational generating function identity for OEIS A212339.

Let D = (1 - 2 * X) * (1 + X + X ^ 2) = 1 - X - X ^ 2 - 2 * X ^ 3.
From the defining recurrence of shortBranches, D * mk (shortBranches f) = mk f
for every sequence f : ℕ → ℚ. Applying this to zeroMarks and a yields
D * zeroMarks = 1 and D * mk a = markedRoot = X * ((zeroMarks - shortLeft) * zeroMarks).
Multiplying by D ^ 2 eliminates zeroMarks and leaves a polynomial identity.
-/

namespace OMA.Helpers

open PowerSeries OMA.S_oeis_a212339

private noncomputable def D : PowerSeries ℚ :=
  (1 - 2 * X) * (1 + X + X ^ 2)

private lemma D_eq : D = 1 - X - X ^ 2 - 2 * X ^ 3 := by
  unfold D
  ring

private lemma mul_mk_shortBranches (f : ℕ → ℚ) :
    D * mk (shortBranches f) = mk f := by
  have hD : D * mk (shortBranches f) =
      mk (shortBranches f) - X * mk (shortBranches f) -
        X * (X * mk (shortBranches f)) -
        X * (X * (X * mk (shortBranches f))) -
        X * (X * (X * mk (shortBranches f))) := by
    rw [D_eq]
    ring
  rw [hD]
  ext n
  match n with
  | 0 =>
    simp [shortBranches]
  | 1 =>
    simp [shortBranches]
  | 2 =>
    simp [shortBranches]
    ring
  | m + 3 =>
    simp [shortBranches]
    ring

private lemma D_mul_zeroMarks : D * zeroMarks = 1 := by
  unfold zeroMarks
  rw [mul_mk_shortBranches]
  ext n
  cases n <;> simp

private lemma D_mul_mk_a : D * mk a = markedRoot := by
  unfold a
  rw [mul_mk_shortBranches]
  ext n
  simp

theorem main_proof :
    (1 - 2 * X) ^ 3 * (1 + X + X ^ 2) ^ 3 * mk a =
      X ^ 4 * (5 + 4 * X + 4 * X ^ 2) := by
  have h1 : (1 - 2 * X) ^ 3 * (1 + X + X ^ 2) ^ 3 * mk a =
      D ^ 2 * (D * mk a) := by
    unfold D
    ring
  rw [h1, D_mul_mk_a]
  unfold markedRoot
  have h2 : D ^ 2 * (X * ((zeroMarks - shortLeft) * zeroMarks)) =
      X * ((D * zeroMarks - D * shortLeft) * (D * zeroMarks)) := by
    ring
  rw [h2, D_mul_zeroMarks, D_eq]
  unfold shortLeft
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a212339.main := OMA.Helpers.main_proof
