import OMAStatements.S_mo_236514
import Mathlib

open OMA.S_mo_236514

private def cliques (i : Fin 6) : Finset (Fin 6) :=
  (![({0,1,2} : Finset (Fin 6)),
      {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}, {3,4,5}] : Fin 6 → Finset (Fin 6)) i

private def f (i : Fin 6) : C3 :=
  ⟨cliques i, by
    fin_cases i <;> decide⟩

private theorem hbij : Function.Bijective f := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_236514.main := by
  constructor
  · decide
  · let e : Fin 6 ≃ C3 := Equiv.ofBijective f hbij
    refine ⟨RelIso.mk e ?_⟩
    intro a b
    change H.Adj (f a) (f b) ↔ G.Adj a b
    simp only [H, G, SimpleGraph.fromRel_adj]
    fin_cases a <;> fin_cases b <;> decide
