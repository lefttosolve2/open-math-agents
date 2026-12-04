import OMAStatements.S_mo_43555

open OMA.S_mo_43555 in
theorem OMA.solution : type_of% @OMA.S_mo_43555.main := by
  classical
  intro n p history actual maxSize pastCost T B _ _ _ _ ⟨a, ha⟩
  let S := Finset.univ.filter (fun b => feasible actual b maxSize pastCost T B)
  have memS (b : Fin n) : b ∈ S ↔ feasible actual b maxSize pastCost T B := by simp [S]
  obtain ⟨b, hb, hmax⟩ := S.exists_max_image (relativeEntropyAfter p history) ⟨a, (memS a).2 ha⟩
  exact ⟨b, (memS b).1 hb, fun b' hb' => hmax b' ((memS b').2 hb')⟩
