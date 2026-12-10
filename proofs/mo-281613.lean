import OMAStatements.S_mo_281613
theorem OMA.solution : type_of% @OMA.S_mo_281613.main := fun A B =>
  ⟨⟨B.toLinearMap.quotKerEquivRange, fun _ => rfl, fun _ _ => by simp [Submodule.Quotient.eq, sub_eq_zero], Submodule.Quotient.norm_mk_le _, fun q _ h => (Submodule.Quotient.norm_mk_lt q h).imp fun _ ⟨h, k⟩ => ⟨h ▸ rfl, k⟩⟩,
   fun E l _ g => ⟨⟨⟨fun u => ⟨⟨u - E g, by simp [u.2.2, l]⟩, by simp [u.2.1]⟩, fun v => ⟨v + E g, by simp [v.2], by simp [l]⟩, fun _ => by simp, fun _ => by simp⟩, fun _ => rfl⟩,
     fun C _ b u a c => by simpa [a] using (norm_le_norm_sub_add _ _).trans (add_le_add (b ⟨u - E g, by simp [c, l]⟩) (E.le_opNorm _))⟩⟩
