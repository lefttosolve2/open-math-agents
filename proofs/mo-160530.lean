import OMAStatements.S_mo_160530

namespace MO160530

open OMA.S_mo_160530

theorem one_row : ∀ r₁ : Fin 4 → Bool, ∃ r : Fin 4 → Bool, dot r r₁ = 0 := by
  decide +kernel

theorem two_rows : ∀ r₁ r₂ : Fin 4 → Bool, dot r₁ r₂ = 0 →
    ∃ r : Fin 4 → Bool, dot r r₁ = 0 ∧ dot r r₂ = 0 := by
  decide +kernel

theorem three_rows : ∀ r₁ r₂ r₃ : Fin 4 → Bool, dot r₁ r₂ = 0 → dot r₁ r₃ = 0 → dot r₂ r₃ = 0 →
    ∃ r : Fin 4 → Bool, dot r r₁ = 0 ∧ dot r r₂ = 0 ∧ dot r r₃ = 0 := by
  decide +kernel

end MO160530

open OMA.S_mo_160530 in
theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  constructor
  · refine ⟨![![true, true, true, true], ![true, false, true, false],
      ![true, true, false, false], ![true, false, false, true]], ?_, ?_⟩
    · unfold Ortho
      decide +kernel
    · decide +kernel
  · rintro m ⟨M, hO, hno⟩
    by_contra hlt
    have hm : m < 4 := not_le.mp hlt
    apply hno
    interval_cases m
    · exact ⟨fun _ => true, fun i => i.elim0⟩
    · obtain ⟨r, h⟩ := MO160530.one_row (M 0)
      refine ⟨r, fun i => ?_⟩
      fin_cases i
      exact h
    · obtain ⟨r, h1, h2⟩ := MO160530.two_rows (M 0) (M 1) (hO 0 1 (by decide))
      refine ⟨r, fun i => ?_⟩
      fin_cases i
      · exact h1
      · exact h2
    · obtain ⟨r, h1, h2, h3⟩ := MO160530.three_rows (M 0) (M 1) (M 2) (hO 0 1 (by decide))
        (hO 0 2 (by decide)) (hO 1 2 (by decide))
      refine ⟨r, fun i => ?_⟩
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
