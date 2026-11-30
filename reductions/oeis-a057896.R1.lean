import OMAStatements.S_oeis_a057896

-- Reduction oeis-a057896.R1 of A057896 (Bennett): n expressible as m^k - m in more than one way.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a057896_R1

/-- No number outside the nine listed ones has two such representations (the open core, which is
Bennett's conjecture). -/
def H1 : Prop :=
  ∀ n : ℕ, _root_.OMA.S_oeis_a057896.IsTerm n → (n = 0 ∨ n = 6 ∨ n = 30 ∨ n = 210 ∨ n = 240 ∨ n = 2184 ∨ n = 8190 ∨ n = 78120 ∨
      n = 24299970)

/-- Each of the nine listed numbers has two, with explicit pairs (a finite check). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 0 ∨ n = 6 ∨ n = 30 ∨ n = 210 ∨ n = 240 ∨ n = 2184 ∨ n = 8190 ∨ n = 78120 ∨
      n = 24299970) → _root_.OMA.S_oeis_a057896.IsTerm n

lemma h2_true : H2 := by
  intro n hn
  simp only [_root_.OMA.S_oeis_a057896.IsTerm]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 1, 0, 2, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 2, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 6, 2, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 15, 2, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 16, 2, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 13, 3, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 91, 2, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 280, 2, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, 5, 4930, 2, by decide, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057896.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a057896_R1
