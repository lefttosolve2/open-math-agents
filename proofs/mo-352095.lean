import OMAStatements.S_mo_352095

namespace OMA.S_mo_352095

lemma a2 : labelled 2 axisSide = 8 * (Nat.choose 2 2) ^ 2 := by decide +kernel
lemma a3 : labelled 3 axisSide = 8 * (Nat.choose 3 2) ^ 2 := by decide +kernel
lemma a4 : labelled 4 axisSide = 8 * (Nat.choose 4 2) ^ 2 := by decide +kernel
lemma d2 : 12 * labelled 2 diagSide = 8 * (2 * (2 - 1) ^ 2 * (2 - 2)) := by decide +kernel
lemma d3 : 12 * labelled 3 diagSide = 8 * (3 * (3 - 1) ^ 2 * (3 - 2)) := by decide +kernel
lemma d4 : 12 * labelled 4 diagSide = 8 * (4 * (4 - 1) ^ 2 * (4 - 2)) := by decide +kernel

end OMA.S_mo_352095

open OMA.S_mo_352095 in
theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨a2, d2⟩
  · exact ⟨a3, d3⟩
  · exact ⟨a4, d4⟩
