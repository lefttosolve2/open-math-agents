import OMAStatements.S_mo_74651

open OMA.S_mo_74651

theorem OMA.solution : type_of% @OMA.S_mo_74651.main := by
  intro P _ deg h g A N K adj rr
  have h0 := rr 0
  have h1 := rr K
  simp only [sub_zero, sub_self, map_zero] at h0 h1
  have hK : deg K = deg A + deg N := by rw [adj, map_add]
  have key : deg A + deg N = 2 * (g : ℤ) - 2 := by linarith
  refine ⟨by linarith, ?_⟩
  constructor
  · intro e
    have : (g : ℤ) = 1 := by linarith
    exact_mod_cast this
  · intro e
    have : (g : ℤ) = 1 := by exact_mod_cast e
    linarith
