import OMAStatements.S_mo_431806

open OMA.S_mo_431806
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_431806.main := by
  intro S _ f g m _ _ hcomm hg ⟨x, hx⟩
  have hm : (g * f) ^ m = f ^ m := by rw [hcomm.mul_pow, hg, one_mul]
  refine ⟨x, hx.mono ?_⟩
  rintro y ⟨k, rfl⟩
  refine ⟨(m : ℤ) * k, ?_⟩
  change ((g * f) ^ ((m : ℤ) * k)) x = ((f ^ m) ^ k) x
  rw [zpow_mul, zpow_natCast, hm]
