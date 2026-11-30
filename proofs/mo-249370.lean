import OMAStatements.S_mo_249370

-- Problem: completely prime complete filters of [0,1] (MathOverflow 249370)
-- Upstream: statements/mo-249370.lean (declaration OMA.S_mo_249370.main)
-- a = inf F lies in F and a ≠ 0; a is the join of [0, a), so some s < a lies in F, contradiction.

namespace OMA.P249370

open unitInterval OMA.S_mo_249370

theorem sSup_Iio_self (a : unitInterval) : sSup (Set.Iio a) = a := by
  apply le_antisymm (sSup_le fun _ h => le_of_lt h)
  by_contra h
  push Not at h
  obtain ⟨c, hc1, hc2⟩ := exists_between h
  exact absurd (le_sSup (show c ∈ Set.Iio a from hc2)) (not_le.2 hc1)

end OMA.P249370

open OMA.P249370 OMA.S_mo_249370 in
theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, -, hinf, hbot, hprime⟩
  have ha := hinf F le_rfl
  obtain ⟨s, hs, hsF⟩ := hprime (Set.Iio (sInf F)) (by rw [sSup_Iio_self]; exact ha)
  exact absurd (sInf_le hsF) (not_le.2 hs)
