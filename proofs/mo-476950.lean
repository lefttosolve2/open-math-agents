import OMAStatements.S_mo_476950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hff hgg hfg
  have hf : ∀ x, f (f x) = f x := fun x => DFunLike.congr_fun hff x
  have hg : ∀ x, g (g x) = g x := fun x => DFunLike.congr_fun hgg x
  have hc : ∀ x, f (g x) = g (f x) := fun x => DFunLike.congr_fun hfg x
  intro p
  have hp : ∀ x, p x = f (g x) := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine sSupHom.ext fun x => ?_
    show f (g (f (g x))) = f (g x)
    rw [← hc (g x), hg, hf]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ?_⟩
      · show f (f (g y)) = f (g y)
        exact hf _
      · show g (f (g y)) = f (g y)
        rw [← hc (g y), hg]
    · rintro ⟨h1, h2⟩
      refine ⟨x, ?_⟩
      show f (g x) = x
      rw [h2, h1]
  · refine sSupHom.ext fun x => ?_
    show f (g (f x)) = f (g x)
    rw [← hc x, hf]
  · refine sSupHom.ext fun x => ?_
    show f (g (g x)) = f (g x)
    rw [hg]
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      refine sSupHom.ext fun x => ?_
      have a : q (f (g x)) = q (g x) := DFunLike.congr_fun h1 (g x)
      have b : q (g x) = q x := DFunLike.congr_fun h2 x
      show q (f (g x)) = q x
      rw [a, b]
    · intro h
      have hq : ∀ x, q (f (g x)) = q x := fun x => DFunLike.congr_fun h x
      refine ⟨sSupHom.ext fun x => ?_, sSupHom.ext fun x => ?_⟩
      · show q (f x) = q x
        rw [← hq (f x), ← hc x, hf, hq]
      · show q (g x) = q x
        rw [← hq (g x), hg, hq]
