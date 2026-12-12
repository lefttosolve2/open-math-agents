import OMAStatements.S_mo_326459
open OMA.S_mo_326459
theorem OMA.solution : type_of% @OMA.S_mo_326459.main := fun d l J Z p hl hh hp a ha b hb c hc e _ => ⟨fun ⟨⟨v, u⟩, h⟩ => ⟨(v + p b - p e, u), by simp_all; abel⟩, fun _ => rfl, (fun B => ⟨B, fun _ => B.2.nonempty⟩) ⟨fun _ _ h => by ext <;> simp_all, fun ⟨⟨v, u⟩, h1, h2⟩ => have hz := hh v (by simpa [h1] using sub_mem hc (add_mem ha (hl u))); ⟨⟨(v + p e - p b, u), by simp [hz, h1], by simp [hz, ← sub_eq_sub_iff_sub_eq_sub.1 h2]⟩, by simp⟩⟩⟩
