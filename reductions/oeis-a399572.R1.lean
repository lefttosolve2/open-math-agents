import OMAStatements.S_oeis_a399572

-- Reduction oeis-a399572.R1 of A399572: the triangular numbers in the Padovan sequence.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a399572_R1

/-- No Padovan number outside the eight listed ones is triangular (the open core). -/
def H1 : Prop :=
  ∀ m : ℕ, ((∃ n : ℕ, m = _root_.OMA.S_oeis_a399572.padovan n) ∧ ∃ k : ℕ, m = k * (k + 1) / 2) →
    (m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 21 ∨ m = 28 ∨ m = 351 ∨ m = 465 ∨ m = 1081)

/-- Each of the eight listed numbers is both a Padovan number and triangular
(a finite check: the Padovan indices are 1, 0, 10, 17, 18, 27, 28, 31). -/
def H2 : Prop :=
  ∀ m : ℕ, (m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 21 ∨ m = 28 ∨ m = 351 ∨ m = 465 ∨ m = 1081) →
    ((∃ n : ℕ, m = _root_.OMA.S_oeis_a399572.padovan n) ∧ ∃ k : ℕ, m = k * (k + 1) / 2)

set_option maxRecDepth 100000 in
lemma h2_true : H2 := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide +kernel⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨0, by decide +kernel⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨⟨10, by decide +kernel⟩, ⟨2, by norm_num⟩⟩
  · exact ⟨⟨17, by decide +kernel⟩, ⟨6, by norm_num⟩⟩
  · exact ⟨⟨18, by decide +kernel⟩, ⟨7, by norm_num⟩⟩
  · exact ⟨⟨27, by decide +kernel⟩, ⟨26, by norm_num⟩⟩
  · exact ⟨⟨28, by decide +kernel⟩, ⟨30, by norm_num⟩⟩
  · exact ⟨⟨31, by decide +kernel⟩, ⟨46, by norm_num⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399572.main := by
  intro h1 h2
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 m h, fun h => h2 m h⟩

end OMA.R_oeis_a399572_R1
