import OMAStatements.S_mo_249370
import Mathlib

-- Proof against a statement another account has sent (pull request 133589); not merged yet.
-- m = inf F lies in F; by density m = sup {x | x < m}, so complete primeness puts some x < m in F,
-- contradicting m <= x.

open OMA.S_mo_249370 unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, hup, hinf, _, hprime⟩
  set m := sInf F with hm
  have hmF : m ∈ F := hinf F le_rfl
  have hsup : sSup (Set.Iio m) = m := by
    apply le_antisymm
    · exact sSup_le (fun x hx => le_of_lt hx)
    · by_contra hlt
      push_neg at hlt
      obtain ⟨d, hd1, hd2⟩ := exists_between hlt
      have : d ≤ sSup (Set.Iio m) := le_sSup hd2
      exact absurd hd1 (not_lt.mpr this)
  rw [← hsup] at hmF
  obtain ⟨x, hx, hxF⟩ := hprime _ hmF
  have : m ≤ x := sInf_le hxF
  exact absurd hx (not_lt.mpr this)