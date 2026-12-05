import OMAStatements.S_mo_501482
open OMA.S_mo_501482
namespace OMAAux_S_mo_501482

theorem main_aux :
    ∃ f : (Bool × Bool) → (Bool × Bool) × Bool,
      Monotone f ∧
      LeftAdjointable f id Prod.fst (fun x => x.1.1) ∧
      LeftAdjointable f id Prod.snd (fun x => x.1.2) ∧
      ¬ LeftAdjointable f id id Prod.fst  := by
  refine ⟨fun x => (x, x.1 && x.2), ?_, ?_, ?_, ?_⟩
  · intro a b h
    refine ⟨h, ?_⟩
    obtain ⟨h1, h2⟩ := h
    revert h1 h2
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    revert a1 a2 b1 b2
    decide
  · refine ⟨rfl, fun a => (a, false), fun a => ((a, false), false), ?_, ?_, ?_⟩
    · unfold GaloisConnection; decide
    · unfold GaloisConnection; decide
    · funext a; cases a <;> rfl
  · refine ⟨rfl, fun a => (false, a), fun a => ((false, a), false), ?_, ?_, ?_⟩
    · unfold GaloisConnection; decide
    · unfold GaloisConnection; decide
    · funext a; cases a <;> rfl
  · rintro ⟨_, l, r, h1, h2, h3⟩
    have hl : ∀ x, l x = x := by
      intro x
      exact le_antisymm ((h1 x x).mpr le_rfl) ((h1 x (l x)).mp le_rfl)
    have hr : r (true, true) = ((true, true), false) := by
      refine le_antisymm ((h2 _ _).mpr le_rfl) ?_
      have h4 := (h2 (true, true) (r (true, true))).mp le_rfl
      exact ⟨h4, Bool.false_le _⟩
    have := congrFun h3 (true, true)
    simp only [Function.comp_apply, hl, id_eq, hr] at this
    exact absurd (congrArg Prod.snd this) (by decide)
end OMAAux_S_mo_501482

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by exact @OMAAux_S_mo_501482.main_aux
