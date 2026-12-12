import OMAStatements.S_oeis_a091680

open OMA.S_oeis_a091680 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091680.main) := fun bound =>
  (by decide : ¬ ({0, 3, 15, 25, 26, 28, 30, 31, 33, 36, 46, 51, 60} : Finset ℕ).card ≤ 12)
    (bound 9183438626 (by decide) _ (by unfold IsPalin4; decide +kernel))
