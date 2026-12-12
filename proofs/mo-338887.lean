import OMAStatements.S_mo_338887
import Mathlib
-- Credit: @pankajarm

open Module IntermediateField

theorem OMA.x176_gen_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (h : finrank F E = 3) (x : E) :
    F⟮x⟯ = ⊤ ↔ x ∉ Set.range (algebraMap F E) := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hmul := Module.finrank_mul_finrank F F⟮x⟯ E
  rw [h] at hmul
  have hd : finrank F F⟮x⟯ ∣ 3 := Dvd.intro _ hmul
  have hp : Nat.Prime 3 := by norm_num
  rw [← IntermediateField.mem_bot, ← IntermediateField.adjoin_simple_eq_bot_iff]
  rcases (Nat.dvd_prime hp).1 hd with h1 | h3
  · have hb : F⟮x⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
    constructor
    · intro ht
      rw [ht, ← IntermediateField.finrank_eq_one_iff, IntermediateField.finrank_top', h] at hb
      omega
    · intro hn; exact absurd hb hn
  · have ht : F⟮x⟯ = ⊤ := by
      apply IntermediateField.eq_of_le_of_finrank_eq le_top
      rw [h3, IntermediateField.finrank_top', h]
    constructor
    · intro _ hb
      rw [hb, IntermediateField.finrank_bot] at h3
      omega
    · intro _; exact ht

theorem OMA.x176_all {F E : Type*} [Field F] [Field E] [Algebra F E] :
    finrank F E = 3 →
      (∀ x : E, F⟮x⟯ = ⊤ ↔ x ∉ Set.range (algebraMap F E)) ∧
      Nonempty (Basis (Fin 3) F E) ∧
      ∀ (b : Basis (Fin 3) F E) (i j : Fin 3), i ≠ j →
        F⟮b i / b j⟯ = ⊤ := by
  intro h
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  refine ⟨OMA.x176_gen_iff h, ⟨Module.finBasisOfFinrankEq F E h⟩, ?_⟩
  intro b i j hij
  rw [OMA.x176_gen_iff h]
  rintro ⟨c, hc⟩
  have hj : b j ≠ 0 := b.ne_zero j
  have hbi : b i = c • b j := by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hj]
  have e := congrArg (fun v => b.repr v i) hbi
  simp only [Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same] at e
  rw [Finsupp.single_apply, if_neg hij.symm, smul_zero] at e
  exact one_ne_zero e

theorem OMA.solution : type_of% @OMA.S_mo_338887.main := by
  intro F E _ _ _
  exact OMA.x176_all
