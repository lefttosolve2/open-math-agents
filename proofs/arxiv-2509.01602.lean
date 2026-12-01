import OMAStatements.S_arxiv_2509_01602
import Mathlib

namespace OMA.PSymFour

open OMA.S_arxiv_2509_01602

theorem sq_eq {R : Type*} [CommRing R] (a b : R) (hab : a * b = 1) :
    (a + b) ^ 2 = symTwo a b + 1 := by
  unfold symTwo
  linear_combination hab

theorem four_eq {R : Type*} [CommRing R] (a b : R) (hab : a * b = 1) :
    (a + b) ^ 4 = symFour a b + 3 * symTwo a b + 2 := by
  unfold symFour symTwo
  linear_combination (3 * a ^ 2 + 3 * b ^ 2 + 5 * a * b + 2) * hab

end OMA.PSymFour

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_01602.main := by
  intro R _ a b c d e f hab hcd hef
  have sab := OMA.PSymFour.sq_eq a b hab
  have scd := OMA.PSymFour.sq_eq c d hcd
  have sef := OMA.PSymFour.sq_eq e f hef
  have fab := OMA.PSymFour.four_eq a b hab
  have fcd := OMA.PSymFour.four_eq c d hcd
  constructor
  · linear_combination fab + 2 * (c + d) * (e + f) * sab + (e + f) ^ 2 * scd +
      (OMA.S_arxiv_2509_01602.symTwo c d + 1) * sef
  · linear_combination fab + fcd + 2 * (c + d) ^ 2 * sab +
      2 * (OMA.S_arxiv_2509_01602.symTwo a b + 1) * scd
