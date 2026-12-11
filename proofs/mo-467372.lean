import OMAStatements.S_mo_467372

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_467372.main := fun T b =>
  ⟨fun j k f a => T.map_comp a.op f.op, fun Y d hd => ⟨d b (𝟙 b), fun j f => by simpa using (hd b j (𝟙 b) f).symm, fun h hh => by simpa using hh b (𝟙 b)⟩⟩
