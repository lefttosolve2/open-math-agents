import OMAStatements.S_mo_476950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg
  have ef : ∀ x, f (f x) = f x := fun x => by
    have := DFunLike.congr_fun hf x; simpa using this
  have eg : ∀ x, g (g x) = g x := fun x => by
    have := DFunLike.congr_fun hg x; simpa using this
  have efg : ∀ x, f (g x) = g (f x) := fun x => by
    have := DFunLike.congr_fun hfg x; simpa using this
  intro p
  have pp : ∀ x, p x = f (g x) := fun x => rfl
  have hpf : p.comp f = p := by
    ext x; simp only [sSupHom.comp_apply, pp]; rw [← efg x, ef]
  have hpg : p.comp g = p := by
    ext x; simp only [sSupHom.comp_apply, pp, eg]
  refine ⟨?_, ?_, hpf, hpg, ?_⟩
  · ext x; simp only [sSupHom.comp_apply, pp]; rw [← efg (g x), ef, eg]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp only [pp]
      refine ⟨ef _, ?_⟩
      rw [← efg, eg]
    · rintro ⟨h1, h2⟩
      exact ⟨x, by simp only [pp, h2, h1]⟩
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      have a1 := DFunLike.congr_fun h1 (g x)
      have a2 := DFunLike.congr_fun h2 x
      simp only [sSupHom.comp_apply] at a1 a2 ⊢
      rw [pp, a1, a2]
    · intro h
      constructor
      · ext x
        have a := DFunLike.congr_fun h (f x)
        have b := DFunLike.congr_fun h x
        have c := DFunLike.congr_fun hpf x
        simp only [sSupHom.comp_apply] at a b c ⊢
        rw [← a, c, b]
      · ext x
        have a := DFunLike.congr_fun h (g x)
        have b := DFunLike.congr_fun h x
        have c := DFunLike.congr_fun hpg x
        simp only [sSupHom.comp_apply] at a b c ⊢
        rw [← a, c, b]
