import OMAStatements.S_mo_448551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448551.main := by
  have : Countable ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ) := inferInstanceAs (Countable ((ℚ ⊕ Unit) ⊕ ℚ))
  refine ⟨Order.iso_of_countable_dense _ _, ?_⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense ℚ (Set.Iio (0:ℚ))
  let g : ℚ → ℚ := fun q => (e q : ℚ)
  have gm : StrictMono g := fun a b h => e.strictMono h
  have g0 : ∀ q, g q < 0 := fun q => (e q).2
  have gs : ∀ r : ℚ, r < 0 → ∃ q, g q = r := fun r hr => ⟨e.symm ⟨r, hr⟩, by simp [g]⟩
  let F : WithTop (WithBot ℚ) → WithBot ℚ := fun x =>
    WithTop.recTopCoe ((0:ℚ) : WithBot ℚ) (fun y => WithBot.map g y) x
  have Fbot : F ⊥ = ⊥ := rfl
  have Ftop : F ⊤ = ((0:ℚ) : WithBot ℚ) := rfl
  have Fcoe : ∀ a : ℚ, F (((a : WithBot ℚ)) : WithTop (WithBot ℚ)) = ((g a : ℚ) : WithBot ℚ) := fun a => rfl
  have Fm : StrictMono F := by
    intro x y hxy
    induction x using WithTop.recTopCoe with
    | top => exact absurd hxy (not_lt_of_ge le_top)
    | coe a =>
      induction y using WithTop.recTopCoe with
      | top =>
        induction a using WithBot.recBotCoe with
        | bot => simp [Fbot, Ftop, Fcoe]
        | coe a => simpa [Fbot, Ftop, Fcoe] using g0 a
      | coe b =>
        induction a using WithBot.recBotCoe with
        | bot =>
          induction b using WithBot.recBotCoe with
          | bot => exact absurd hxy (by simp)
          | coe b => simp [Fbot, Ftop, Fcoe]
        | coe a =>
          induction b using WithBot.recBotCoe with
          | bot => exact absurd hxy (by simp)
          | coe b =>
            have : a < b := by exact_mod_cast hxy
            simpa [Fbot, Ftop, Fcoe] using gm this
  refine ⟨OrderEmbedding.ofStrictMono F Fm, ?_⟩
  intro z w hwz hz
  obtain ⟨x, rfl⟩ := hz
  show w ∈ Set.range F
  induction w using WithBot.recBotCoe with
  | bot => exact ⟨⊥, by simp [Fbot, Ftop, Fcoe]⟩
  | coe r =>
    induction x using WithTop.recTopCoe with
    | top =>
      have hr : r ≤ 0 := by simpa [Fbot, Ftop, Fcoe] using hwz
      rcases hr.lt_or_eq with h | h
      · obtain ⟨q, hq⟩ := gs r h
        exact ⟨((q : ℚ) : WithBot ℚ), by simp [Fbot, Ftop, Fcoe, hq]⟩
      · exact ⟨⊤, by simp [Fbot, Ftop, Fcoe, h]⟩
    | coe a =>
      induction a using WithBot.recBotCoe with
      | bot => simp [Fbot, Ftop, Fcoe] at hwz
      | coe a =>
        have hr : r ≤ g a := by simpa [Fbot, Ftop, Fcoe] using hwz
        obtain ⟨q, hq⟩ := gs r (lt_of_le_of_lt hr (g0 a))
        exact ⟨((q : ℚ) : WithBot ℚ), by simp [Fbot, Ftop, Fcoe, hq]⟩
