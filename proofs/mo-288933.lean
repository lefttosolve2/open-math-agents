import OMAStatements.S_mo_288933

/-!
# Infinitude of bounded-length PA sentences with unit variable cost (MO 288933)

For any `n ≥ 5`, the formulas `∀ x_k, x_k = 0` (`Formula.all k (.eq (.var k) .zero)`) have empty
free-variable set and length `5 ≤ n`, giving an injection `ℕ → S n`. Consequently `S n` cannot be
in bijection with `Fin d` for any `d : ℕ`, so neither `First I n x` nor `Second I E n x` can hold.
-/

theorem OMA.solution : type_of% @OMA.S_mo_288933.main := by
  intro I E n hn
  have hnot_counts : ∀ d : ℕ, ¬ OMA.S_mo_288933.Counts (OMA.S_mo_288933.S n) d := by
    intro d ⟨e⟩
    let φ : ℕ → OMA.S_mo_288933.S n := fun k =>
      ⟨OMA.S_mo_288933.Formula.all k (.eq (.var k) .zero), by
        refine ⟨?_, ?_⟩
        · simp [OMA.S_mo_288933.Formula.free, OMA.S_mo_288933.Term.free]
        · simp [OMA.S_mo_288933.Formula.length, OMA.S_mo_288933.Term.length]
          omega⟩
    have hφ_inj : Function.Injective φ := by
      intro k₁ k₂ h
      have hval := congrArg Subtype.val h
      dsimp [φ] at hval
      cases hval
      rfl
    have hinj : Function.Injective (fun k : ℕ => e (φ k)) := e.injective.comp hφ_inj
    have hcard := Fintype.card_le_of_injective (fun k : Fin (d + 1) => e (φ k.val))
      (hinj.comp Fin.val_injective)
    simp at hcard
  refine ⟨?_, ?_⟩
  · rintro ⟨x, a, d, _, hd, _⟩
    exact hnot_counts d hd
  · rintro ⟨x, a, b, d, _, _, hd, _⟩
    exact hnot_counts d hd
