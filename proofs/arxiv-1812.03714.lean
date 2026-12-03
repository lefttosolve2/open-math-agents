import OMAStatements.S_arxiv_1812_03714
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  let p : PartialOrder (Fin 2) := {
    le := fun a b => a = b
    lt := fun _ _ => False
    le_refl := by intro a; rfl
    le_trans := by intro a b c hab hbc; exact hab.trans hbc
    le_antisymm := by intro a b hab hba; exact hab
    lt_iff_le_not_ge := by simp
  }
  have hr : ∀ f g : Fin 2, (∃ j, @IsLUB (Fin 2) p.toLE {f, g} j) ∨
      @upperBounds (Fin 2) p.toLE ({f, g} : Set (Fin 2)) = ∅ := by
    intro f g
    fin_cases f <;> fin_cases g
    · left
      refine ⟨0, ?_⟩
      constructor
      · intro x hx
        change x = 0
        simpa using hx
      · intro y hy
        exact hy (a := 0) (by simp)
    · right
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h0 := hx (a := (0 : Fin 2)) (by simp)
      have h1 := hx (a := (1 : Fin 2)) (by simp)
      change 0 = x at h0
      change 1 = x at h1
      exact Fin.zero_ne_one (h0.trans h1.symm)
    · right
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h0 := hx (a := (0 : Fin 2)) (by simp)
      have h1 := hx (a := (1 : Fin 2)) (by simp)
      change 0 = x at h0
      change 1 = x at h1
      exact Fin.zero_ne_one (h0.trans h1.symm)
    · left
      refine ⟨1, ?_⟩
      constructor
      · intro x hx
        change x = 1
        simpa using hx
      · intro y hy
        exact hy (a := 1) (by simp)
  obtain ⟨m, hm⟩ := (@h (Fin 2) inferInstance p).mpr hr 0 1
  have h0 := hm.1 (show (0 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) by simp)
  have h1 := hm.1 (show (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) by simp)
  change m = 0 at h0
  change m = 1 at h1
  exact Fin.zero_ne_one (h0.symm.trans h1)
