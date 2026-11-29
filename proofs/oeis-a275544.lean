import OMAStatements.S_oeis_a275544

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a275544

private lemma outcomes_neg_eq (i : ℕ) :
    outcomes (-1) i = (outcomes 1 i).image (fun x => -x) := by
  induction i with
  | zero => simp [outcomes]
  | succ i ih =>
    simp only [outcomes, ih, Finset.image_union, Finset.image_image]
    congr 1
    · refine Finset.image_congr fun x _ => by dsimp only [Function.comp_apply]; ring
    · refine Finset.image_congr fun x _ => by dsimp only [Function.comp_apply]; ring

theorem solution_proof : ∀ i : ℕ, a i = aMinus i := by
  intro i
  unfold a aMinus
  rw [outcomes_neg_eq, Finset.card_image_of_injective _ neg_injective]

end OMA.S_oeis_a275544

theorem OMA.solution : type_of% @OMA.S_oeis_a275544.main :=
  OMA.S_oeis_a275544.solution_proof
