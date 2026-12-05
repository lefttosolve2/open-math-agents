import OMAStatements.S_mo_237098

open OMA.S_mo_237098

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hmono : StrictMono ratio := by
    intro i j hij
    have hij' : (i : ℚ) < j := by exact_mod_cast hij
    have hi : (0 : ℚ) < (i : ℚ) + 3 := by positivity
    have hj : (0 : ℚ) < (j : ℚ) + 3 := by positivity
    unfold ratio
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hp : 0 < ((j : ℚ) - i) * (((i : ℚ) + 3) * ((j : ℚ) + 3) + 1) := by positivity
    nlinarith
  refine ⟨?_, ?_, hmono, Set.infinite_range_of_injective hmono.injective⟩
  · intro t
    ring
  · intro n
    unfold ratio
    apply (one_lt_div (by positivity)).2
    have hn : (0 : ℚ) ≤ n := by positivity
    nlinarith