import OMAStatements.S_mo_342071
import Mathlib

/-!
If every global point of `A` (through `m`) factors through `n`, then `m ≫ χ n` and
`χ₀ A ≫ truth` agree on all global points (maps into the terminal `Ω₀` are unique), hence are
equal since points separate morphisms, and the pullback square of `n` gives the factorization.
In `Type u` the points `PUnit ⟶ X` are the constant maps, which gives the remaining clauses.
-/

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_342071.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ c hpt A B X m n _ _
    constructor
    · rintro ⟨k, rfl⟩ p ⟨a, rfl⟩
      exact ⟨a ≫ k, by rw [Category.assoc]⟩
    · intro h
      have hclaim : m ≫ c.χ n = c.χ₀ A ≫ c.truth := by
        apply hpt
        intro p
        obtain ⟨b, hb⟩ := h (p ≫ m) ⟨p, rfl⟩
        rw [← Category.assoc, ← hb, Category.assoc, (c.isPullback n).w, ← Category.assoc,
          ← Category.assoc, Subsingleton.elim (b ≫ c.χ₀ B) (p ≫ c.χ₀ A)]
      exact ⟨(c.isPullback n).lift m (c.χ₀ A) hclaim, (c.isPullback n).lift_fst _ _ _⟩
  · intro X Y f g h
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (h (TypeCat.ofHom fun _ => x)) PUnit.unit
  · intro X Y f
    refine ⟨epi_iff_surjective f, ?_⟩
    constructor
    · intro hs p
      obtain ⟨x, hx⟩ := hs (p PUnit.unit)
      refine ⟨TypeCat.ofHom fun _ => x, ?_⟩
      apply ConcreteCategory.hom_ext
      intro u
      exact hx
    · intro hs y
      obtain ⟨p, hp⟩ := hs (TypeCat.ofHom fun _ => y)
      exact ⟨p PUnit.unit, ConcreteCategory.congr_hom hp PUnit.unit⟩
