import Mathlib

namespace OMA.S_oeis_a113543

def triangular (j : ℕ) : ℕ := j * (j + 1) / 2

def isSquarefree (k : ℕ) : Bool :=
  (List.range (k + 1)).all fun d => d < 2 || k % (d ^ 2) != 0

def isTrianglefree (k : ℕ) : Bool :=
  (List.range (k + 1)).all fun j => triangular j < 2 || k % triangular j != 0

def isSquareTriangular (k : ℕ) : Bool :=
  (List.range (k + 1)).any (fun j => j ^ 2 == k) &&
    (List.range (k + 1)).any (fun j => triangular j == k)

def countTo (n : ℕ) (test : ℕ → Bool) : ℤ :=
  ((List.range n).countP fun j => test (j + 1) : ℕ)

/-- The counting identity in the entry's comments. -/
theorem main : ∀ n : ℕ,
    countTo n (fun k => isSquarefree k && isTrianglefree k) =
      (n : ℤ) - countTo n isSquarefree - countTo n isTrianglefree +
        countTo n isSquareTriangular := by
  sorry

end OMA.S_oeis_a113543
