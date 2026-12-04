import OMAStatements.S_oeis_a227369

open OMA.S_oeis_a227369

namespace OMA.S_oeis_a227369

def fresh (k : ℕ) : Prop := ∀ j < k, a227183 j ≠ a227183 k

lemma first_four : a227368 4 = 4 := by
  have h : a227183 4 = 4 := by decide
  have hc : Nat.count (fun k => a227183 k = 4) 4 = 0 := by decide
  have he := Nat.nth_count (p := fun k => a227183 k = 4) h
  rwa [hc] at he

lemma fifth_fresh : a227369 4 = 5 := by
  letI : DecidablePred fresh := fun k => inferInstanceAs (Decidable (∀ j < k, a227183 j ≠ a227183 k))
  have h : fresh 5 := by decide
  have hc : Nat.count fresh 5 = 4 := by decide
  have he := Nat.nth_count h
  rwa [hc] at he

end OMA.S_oeis_a227369

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227369.main) := by
  intro h
  have he := h 4
  rw [a227370, first_four, fifth_fresh] at he
  have h5 : a227183 5 = 3 := by decide
  rw [h5] at he
  omega
