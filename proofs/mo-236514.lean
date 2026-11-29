import OMAStatements.S_mo_236514

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_mo_236514_Proof

open OMA.S_mo_236514

private def cliques : Fin 6 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}
  | 2 => {1, 2, 4}
  | 3 => {1, 3, 4}
  | 4 => {2, 3, 4}
  | 5 => {3, 4, 5}

private lemma cliques_mem (i : Fin 6) : cliques i ∈ C3 := by
  fin_cases i <;> decide

private lemma cliques_inj : Function.Injective cliques := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

private lemma C3_card : C3.card = 6 := by decide

private noncomputable def cliqueEquiv : Fin 6 ≃ C3 :=
  Equiv.ofBijective (fun i => ⟨cliques i, cliques_mem i⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => cliques_inj (congrArg Subtype.val h), by simp [C3_card]⟩

private noncomputable def cliqueIso : G ≃g H where
  toEquiv := cliqueEquiv
  map_rel_iff' := by
    intro a b
    simp only [cliqueEquiv, Equiv.ofBijective_apply, H, SimpleGraph.fromRel_adj, ne_eq,
      Subtype.mk.injEq]
    fin_cases a <;> fin_cases b <;> decide

end OMA_mo_236514_Proof

theorem OMA.solution : type_of% @OMA.S_mo_236514.main :=
  ⟨OMA_mo_236514_Proof.C3_card, ⟨OMA_mo_236514_Proof.cliqueIso⟩⟩
