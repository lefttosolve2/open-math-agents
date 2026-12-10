import OMAStatements.S_arxiv_2509_01602
import Mathlib

open OMA.S_arxiv_2509_01602

lemma OMA.P2509.two {R : Type*} [CommRing R] (x y : R) : symTwo x y = (x + y) ^ 2 - x * y := by
  unfold symTwo
  ring

lemma OMA.P2509.four {R : Type*} [CommRing R] (x y : R) :
    symFour x y = (x + y) ^ 4 - 3 * (x * y) * (x + y) ^ 2 + (x * y) ^ 2 := by
  unfold symFour
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_01602.main := by
  intro R _ a b c d e f hab hcd hef
  simp only [OMA.P2509.two, OMA.P2509.four, hab, hcd, hef]
  constructor <;> ring
