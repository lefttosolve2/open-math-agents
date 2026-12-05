import OMAStatements.S_mo_203019
import Mathlib

/-!
The condition does not depend on the number of variables as long as there is at least one:
a nonzero form of a given degree exists exactly when that degree is a natural number, since a
power of the first variable is a nonzero form. So a test family in one polynomial ring can be
replaced by powers of a variable in the other ring, with the same vanishing pattern and degrees.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203019.main := by
  classical
  intro d n _ _ b
  have key : ∀ m m' : ℕ, 0 < m → OMA.S_mo_203019.SplitSS m b →
      OMA.S_mo_203019.SplitSS m' b := by
    intro m m' hm h r hr hrn a f hf hne
    obtain ⟨g, hg⟩ : ∃ g : {I : Finset (Fin n) // I.card = r} → MvPolynomial (Fin m) ℂ,
        ∀ I, g I = if f I = 0 then 0 else
          MvPolynomial.X ⟨0, hm⟩ ^ ((∑ i ∈ I.1, b i) - a).toNat := ⟨_, fun I => rfl⟩
    refine h r hr hrn a g (fun I => ?_) ?_
    · by_cases hI : f I = 0
      · exact Or.inl (by rw [hg I, if_pos hI])
      · obtain ⟨e, he, -⟩ := (hf I).resolve_left hI
        refine Or.inr ⟨((∑ i ∈ I.1, b i) - a).toNat, Int.toNat_of_nonneg (by omega), ?_⟩
        rw [hg I, if_neg hI]
        have hX := (MvPolynomial.isHomogeneous_X ℂ (⟨0, hm⟩ : Fin m)).pow
          ((∑ i ∈ I.1, b i) - a).toNat
        rw [one_mul] at hX
        exact hX
    · obtain ⟨I, hI⟩ := hne
      refine ⟨I, ?_⟩
      rw [hg I, if_neg hI]
      exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  exact ⟨key _ _ (by omega), key _ _ (by omega)⟩
