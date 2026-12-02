import Mathlib

namespace OMA.S_mo_402025

/-- The reduced Coxeter words occurring in the mixed braid relation for the path on three vertices. -/
def mixedWords {A : Type*} [Mul A] (a b c : A) : Fin 6 → A :=
  ![a * c * b * a, a * c * b * c, b * a * c, a * b * a * c, c * b * a * c, a * c * b]

/-- MathOverflow 402025, question by Gianfranco Oldani (CC BY-SA 4.0).
On an induced path with the first listed braid rule on one edge and the second on the
other, six distinct reduced Coxeter words in the shifted generators are linearly dependent.
The real parameter enters the relations through the structure map. -/
theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℝ A] (q : ℝ) (x y z : A),
      x * x = (algebraMap ℝ A q - 1) * x + algebraMap ℝ A q →
      y * y = (algebraMap ℝ A q - 1) * y + algebraMap ℝ A q →
      z * z = (algebraMap ℝ A q - 1) * z + algebraMap ℝ A q →
      x * z = z * x →
      x * y * x - y * x * y = (1 - algebraMap ℝ A q) * (x - y) →
      y * z * y - z * y * z = -(algebraMap ℝ A q) * (y - z) →
      let a := x + 1
      let b := y + 1
      let c := z + 1
      (a * c * b * a + a * c * b * c + (q + 1) • (b * a * c) =
        a * b * a * c + c * b * a * c + (q + 1) • (a * c * b)) ∧
      ¬ LinearIndependent ℝ (mixedWords a b c) := by
  sorry

end OMA.S_mo_402025
