import OMAStatements.S_oeis_a113543

open OMA.S_oeis_a113543

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113543.main) := by
  intro h
  exact (by decide : ¬ (countTo 2 (fun k => isSquarefree k && isTrianglefree k) =
      (2 : ℤ) - countTo 2 isSquarefree - countTo 2 isTrianglefree +
        countTo 2 isSquareTriangular)) (h 2)
