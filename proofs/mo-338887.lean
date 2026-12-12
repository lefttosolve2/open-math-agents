import OMAStatements.S_mo_338887

open OMA.S_mo_338887
open Module IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_338887.main := by
  intro F E _ _ _ h
  letI : Module.Finite F E := Module.finite_of_finrank_pos (by rw [h]; decide)
  have hs : IsSimpleOrder (IntermediateField F E) :=
    IntermediateField.isSimpleOrder_of_finrank_prime F E (by rw [h]; decide)
  have hbot (x : E) : F⟮x⟯ = ⊥ ↔ x ∈ Set.range (algebraMap F E) :=
    adjoin_simple_eq_bot_iff.trans IntermediateField.mem_bot
  have hgen (x : E) : F⟮x⟯ = ⊤ ↔ x ∉ Set.range (algebraMap F E) := by
    constructor
    · intro ht hx
      have he : (⊥ : IntermediateField F E) = ⊤ := ((hbot x).2 hx).symm.trans ht
      have h₁ := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp he
      rw [h] at h₁
      contradiction
    · intro hx
      exact (hs.eq_bot_or_eq_top F⟮x⟯).resolve_left (fun hb => hx ((hbot x).1 hb))
  refine ⟨hgen, ⟨Module.finBasisOfFinrankEq F E h⟩, ?_⟩
  intro b i j hij
  apply (hgen _).2
  rintro ⟨a, ha⟩
  have hb : b i = a • b j := by
    rw [Algebra.smul_def]
    exact (div_eq_iff (b.linearIndependent.ne_zero j)).mp ha.symm
  have hc := congrArg (fun v : E => b.repr v i) hb
  simpa [b.repr_self_apply, Ne.symm hij] using hc
