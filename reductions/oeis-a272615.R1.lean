import OMAStatements.S_oeis_a272615

-- Reduction oeis-a272615.R1 of A272615: numbers whose base 2, 3 and 4 digits all descend.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a272615_R1

/-- Nothing outside the nine listed numbers descends in all three bases (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ,
    (_root_.OMA.S_oeis_a272615.DigitsDescending 2 n ∧
      _root_.OMA.S_oeis_a272615.DigitsDescending 3 n ∧
      _root_.OMA.S_oeis_a272615.DigitsDescending 4 n) →
    (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 12 ∨ n = 63 ∨ n = 240)

/-- Each of the nine listed numbers does descend in all three bases (a finite check). -/
def H2 : Prop :=
  ∀ n : ℕ,
    (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 12 ∨ n = 63 ∨ n = 240) →
    (_root_.OMA.S_oeis_a272615.DigitsDescending 2 n ∧
      _root_.OMA.S_oeis_a272615.DigitsDescending 3 n ∧
      _root_.OMA.S_oeis_a272615.DigitsDescending 4 n)

lemma h2_true : H2 := by
  intro n hn
  simp only [_root_.OMA.S_oeis_a272615.DigitsDescending]
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272615.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a272615_R1
