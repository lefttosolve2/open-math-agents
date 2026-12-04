import OMAStatements.S_mo_476950
import Mathlib

-- Commuting idempotents: their composite is the idempotent onto the common fixed points.
theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hc p
  have hf' : ∀ x, f (f x) = f x := fun x => by
    have := DFunLike.congr_fun hf x; simpa using this
  have hg' : ∀ x, g (g x) = g x := fun x => by
    have := DFunLike.congr_fun hg x; simpa using this
  have hc' : ∀ x, f (g x) = g (f x) := fun x => by
    have := DFunLike.congr_fun hc x; simpa using this
  have hp : ∀ x, p x = f (g x) := fun x => rfl
  have ppf : ∀ x, p (f x) = p x := fun x => by rw [hp, hp, ← hc', hf']
  have ppg : ∀ x, p (g x) = p x := fun x => by rw [hp, hp, hg']
  have ppp : ∀ x, p (p x) = p x := fun x => (ppf (g x)).trans (ppg x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x; exact ppp x
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨by rw [hp, hf'], by rw [hp, ← hc', hg']⟩
    · rintro ⟨h1, h2⟩
      exact ⟨y, by rw [hp, h2, h1]⟩
  · ext x; exact ppf x
  · ext x; exact ppg x
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      have a := DFunLike.congr_fun h1 (g x)
      have b := DFunLike.congr_fun h2 x
      simp only [sSupHom.comp_apply] at a b ⊢
      rw [hp, a, b]
    · intro h
      have hq : ∀ x, q (p x) = q x := fun x => by
        have := DFunLike.congr_fun h x; simpa using this
      constructor
      · ext x
        simp only [sSupHom.comp_apply]
        rw [← hq (f x), ppf, hq]
      · ext x
        simp only [sSupHom.comp_apply]
        rw [← hq (g x), ppg, hq]
