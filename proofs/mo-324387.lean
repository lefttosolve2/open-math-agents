import OMAStatements.S_mo_324387

/-!
# Verification of the mod-7 Weierstrass and Edwards curve identities

We prove `OMA.S_mo_324387.main` by finite computation over `ZMod 7`, replacing
inversion in `ZMod 7` with `a ↦ a^5` so every identity becomes polynomial and
closes by `decide`.
-/

open OMA.S_mo_324387

namespace OMA.P_mo_324387

private lemma inv_zmod7 (a : F) : a⁻¹ = a ^ 5 := by
  fin_cases a
  · change (0 : F)⁻¹ = (0 : F) ^ 5
    simp
  all_goals exact inv_eq_of_mul_eq_one_right (by decide)

end OMA.P_mo_324387

/-- Proof of `OMA.S_mo_324387.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  simp only [W, E, Xcoord, Ycoord, Ucoord, Vcoord, div_eq_mul_inv, OMA.P_mo_324387.inv_zmod7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
