import OMAStatements.S_mo_320464

open OMA.S_mo_320464


theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hirr
  classical
  let Z : Finset ℤ := (Finset.Icc a b).filter fun x => p.eval x = 0
  have hsub : Z ⊆ p.roots.toFinset := by
    intro x hx
    simp only [Z, Finset.mem_filter, Multiset.mem_toFinset] at hx ⊢
    exact Polynomial.mem_roots'.2 ⟨hirr.ne_zero, hx.2⟩
  calc
    Z.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ 1 := Polynomial.card_roots_le_one_of_irreducible hirr
