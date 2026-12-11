import OMAStatements.S_mo_513430

-- Source: https://mathoverflow.net/questions/513430
-- Credit: @qitanda

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_513430.main := by
  intro C _ _ G A B X hG p _ j h
  let q := pullback.snd p j
  let r := pullback.fst p j
  have triangle : r ≫ p = q ≫ j := pullback.condition
  haveI : Mono q := by
    constructor
    intro Z a b hab
    apply pullback.hom_ext _ hab
    apply hG.def
    intro g
    apply h (g ≫ a ≫ q)
    · simp only [Category.assoc, pullback.condition, q]
    · simp only [Category.assoc, hab, pullback.condition, q]
  haveI : IsRegularEpi q := inferInstanceAs (IsRegularEpi (pullback.snd p j))
  haveI : IsIso q := isIso_of_mono_of_strongEpi q
  refine ⟨inv q ≫ r, ?_, ?_⟩
  · simp [Category.assoc, triangle]
  · intro s hs
    apply hG.def
    intro g
    apply h g
    · simp [Category.assoc, hs]
    · simp [Category.assoc, triangle]
