import OMAStatements.S_mo_476950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg
  have hf' : ∀ x, f (f x) = f x := fun x => DFunLike.congr_fun hf x
  have hg' : ∀ x, g (g x) = g x := fun x => DFunLike.congr_fun hg x
  have hfg' : ∀ x, f (g x) = g (f x) := fun x => DFunLike.congr_fun hfg x
  intro p
  have hp : ∀ x, p x = f (g x) := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine sSupHom.ext fun x => ?_
    show p (p x) = p x
    have e : g (f (g x)) = f (g x) := by rw [← hfg' (g x), hg']
    rw [hp, hp, e, hf']
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      show f (p y) = p y ∧ g (p y) = p y
      rw [hp]
      refine ⟨hf' _, ?_⟩
      rw [← hfg', hg']
    · rintro ⟨h1, h2⟩
      refine ⟨x, ?_⟩
      rw [hp, h2, h1]
  · refine sSupHom.ext fun x => ?_
    show p (f x) = p x
    rw [hp, hp, ← hfg', hf']
  · refine sSupHom.ext fun x => ?_
    show p (g x) = p x
    rw [hp, hp, hg']
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      refine sSupHom.ext fun x => ?_
      show q (p x) = q x
      rw [hp]
      have e1 : q (f (g x)) = q (g x) := DFunLike.congr_fun h1 (g x)
      have e2 : q (g x) = q x := DFunLike.congr_fun h2 x
      rw [e1, e2]
    · intro h
      have hq : ∀ x, q (f (g x)) = q x := fun x => DFunLike.congr_fun h x
      constructor
      · refine sSupHom.ext fun x => ?_
        show q (f x) = q x
        rw [← hq (f x), ← hfg', hf', hq]
      · refine sSupHom.ext fun x => ?_
        show q (g x) = q x
        rw [← hq (g x), hg', hq]
