import OMAStatements.S_mo_212540

namespace OMA.P_mo_212540
open OMA.S_mo_212540

theorem solution : ∀ (w : ℝ → ℝ) (c : ℝ), Continuous w →
    (∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ w t = 0) →
    (∀ t > 0, ∃ s ∈ Set.Icc (0 : ℝ) t, 0 < w s) →
    sInf {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} = 0 := by
  intro w c hw hzero hpos
  set S : Set ℝ := {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)}
  have hmem : ∀ ε > 0, ∃ t ∈ S, t < ε := by
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hzero ε hε
    obtain ⟨s, hs, hws⟩ := hpos t ht0
    have hbdd : BddAbove (w '' Set.Icc (0 : ℝ) t) :=
      (isCompact_Icc.image hw).bddAbove
    have hlt : 0 < sSup (w '' Set.Icc (0 : ℝ) t) :=
      lt_of_lt_of_le hws (le_csSup hbdd ⟨s, hs, rfl⟩)
    refine ⟨t, ⟨ht0, ?_⟩, htε⟩
    simp [hwt, hlt]
  have hne : S.Nonempty := by
    obtain ⟨t, ht, _⟩ := hmem 1 zero_lt_one
    exact ⟨t, ht⟩
  have hlb : ∀ x ∈ S, (0 : ℝ) ≤ x := fun x hx => le_of_lt hx.1
  apply le_antisymm
  · by_contra hgt
    have hpos_inf : 0 < sInf S := not_le.mp hgt
    obtain ⟨t, htS, htlt⟩ := hmem (sInf S) hpos_inf
    have hle : sInf S ≤ t := csInf_le ⟨0, hlb⟩ htS
    linarith
  · exact le_csInf hne hlb

end OMA.P_mo_212540

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := OMA.P_mo_212540.solution
