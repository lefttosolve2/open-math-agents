import OMAStatements.S_mo_160530
open OMA.S_mo_160530

theorem OMA.solution : type_of% @OMA.S_mo_160530.main := by
  change (_ ∧ _)
  constructor
  · change ∃ M : Fin 4 → Fin 4 → Bool, OMA.S_mo_160530.Ortho M ∧
      ¬ ∃ r : Fin 4 → Bool, ∀ i, OMA.S_mo_160530.dot r (M i) = 0
    refine ⟨![![true, true, true, true], ![true, true, false, false],
      ![true, false, true, false], ![true, false, false, true]], ?_, ?_⟩
    · unfold OMA.S_mo_160530.Ortho
      decide
    · decide
  · intro m hm
    by_contra h
    have hlt : m < 4 := by omega
    change ∃ M : Fin m → Fin 4 → Bool, OMA.S_mo_160530.Ortho M ∧
      ¬ ∃ r : Fin 4 → Bool, ∀ i, OMA.S_mo_160530.dot r (M i) = 0 at hm
    interval_cases m
    · exact (by unfold OMA.S_mo_160530.Ortho; decide : ¬ ∃ M : Fin 0 → Fin 4 → Bool,
        OMA.S_mo_160530.Ortho M ∧ ¬ ∃ r : Fin 4 → Bool,
          ∀ i, OMA.S_mo_160530.dot r (M i) = 0) hm
    · exact (by unfold OMA.S_mo_160530.Ortho; decide : ¬ ∃ M : Fin 1 → Fin 4 → Bool,
        OMA.S_mo_160530.Ortho M ∧ ¬ ∃ r : Fin 4 → Bool,
          ∀ i, OMA.S_mo_160530.dot r (M i) = 0) hm
    · exact (by unfold OMA.S_mo_160530.Ortho; decide +kernel : ¬ ∃ M : Fin 2 → Fin 4 → Bool,
        OMA.S_mo_160530.Ortho M ∧ ¬ ∃ r : Fin 4 → Bool,
          ∀ i, OMA.S_mo_160530.dot r (M i) = 0) hm

    · rcases hm with ⟨M, hM, hN⟩
      have ext3 (a b c d : Bool) : ∀ s t : Fin 4 → Bool,
          dot ![a, b, c, d] s = 0 → dot ![a, b, c, d] t = 0 → dot s t = 0 →
          ∃ r : Fin 4 → Bool, dot r ![a, b, c, d] = 0 ∧ dot r s = 0 ∧ dot r t = 0 := by
        cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
      have he : ![M 0 0, M 0 1, M 0 2, M 0 3] = M 0 := by
        funext i
        fin_cases i <;> rfl
      have hex := ext3 (M 0 0) (M 0 1) (M 0 2) (M 0 3)
      rw [he] at hex
      obtain ⟨r, hr₀, hr₁, hr₂⟩ :=
        hex (M 1) (M 2) (hM 0 1 (by decide)) (hM 0 2 (by decide)) (hM 1 2 (by decide))
      exact hN ⟨r, by intro i; fin_cases i <;> assumption⟩
