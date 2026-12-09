import OMAStatements.S_wp_babai_s_problem

open OMA.S_wp_babai_s_problem


namespace OMA.S_wp_babai_s_problem

lemma symmetric_eq (S : Finset (Fin 5)) (h0 : 0 ∉ S) (hs : symmetric S) :
    S = ∅ ∨ S = {1,4} ∨ S = {2,3} ∨ S = {1,2,3,4} := by
  unfold symmetric at hs
  have h1 : 1 ∈ S ↔ (4 : Fin 5) ∈ S := by
    simpa [show -(1 : Fin 5) = 4 by decide] using hs 1
  have h2 : 2 ∈ S ↔ (3 : Fin 5) ∈ S := by
    simpa [show -(2 : Fin 5) = 3 by decide] using hs 2
  by_cases h1' : 1 ∈ S
  · have h4' : (4 : Fin 5) ∈ S := h1.mp h1'
    by_cases h2' : 2 ∈ S
    · have h3' : (3 : Fin 5) ∈ S := h2.mp h2'
      right; right; right
      ext x
      fin_cases x <;> simp [h0, h1', h2', h4', h3']
    · have h3' : (3 : Fin 5) ∉ S := fun h3 => h2' (h2.mpr h3)
      right; left
      ext x
      fin_cases x <;> simp [h0, h1', h2', h4', h3']
  · have h4' : (4 : Fin 5) ∉ S := fun h4 => h1' (h1.mpr h4)
    by_cases h2' : 2 ∈ S
    · have h3' : (3 : Fin 5) ∈ S := h2.mp h2'
      right; right; left
      ext x
      fin_cases x <;> simp [h0, h1', h2', h4', h3']
    · have h3' : (3 : Fin 5) ∉ S := fun h3 => h2' (h2.mpr h3)
      left
      ext x
      fin_cases x <;> simp [h0, h1', h2', h4', h3']

lemma card_eq_of_iso {S T : Finset (Fin 5)} (f : Fin 5 ≃ Fin 5)
    (hf : ∀ x y, y - x ∈ S ↔ f y - f x ∈ T) :
    S.card = T.card := by
  let g : Fin 5 ≃ Fin 5 := f.trans (Equiv.subRight (f 0))
  have hmap : ∀ x, x ∈ S ↔ g x ∈ T := by
    intro x
    have h := hf 0 x
    simpa [g, Equiv.trans_apply] using h
  have himage : S.image g = T := by
    ext t
    constructor
    · intro ht
      rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
      exact (hmap x).mp hx
    · intro ht
      rcases f.surjective (t + f 0) with ⟨x, hx⟩
      refine Finset.mem_image.mpr ⟨x, ?_, ?_⟩
      · apply (hmap x).mpr
        have hgx : g x = t := by
          simp [g, Equiv.trans_apply, hx]
        rw [hgx]
        exact ht
      · simp [g, Equiv.trans_apply, hx]
  calc
    S.card = (S.image g).card := by
      rw [Finset.card_image_of_injective _ g.injective]
    _ = T.card := by rw [himage]

lemma exists_mul_of_classification {S T : Finset (Fin 5)}
    (hcard : S.card = T.card)
    (hS : S = ∅ ∨ S = {1,4} ∨ S = {2,3} ∨ S = {1,2,3,4})
    (hT : T = ∅ ∨ T = {1,4} ∨ T = {2,3} ∨ T = {1,2,3,4}) :
    ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by
  rcases hS with hS | hS | hS | hS <;> rcases hT with hT | hT | hT | hT
  · subst S; subst T
    refine ⟨1, by decide, ?_⟩
    intro x
    simp
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    refine ⟨1, by decide, ?_⟩
    intro x
    simp
  · subst S; subst T
    refine ⟨2, by decide, ?_⟩
    intro x
    fin_cases x <;> decide
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    refine ⟨2, by decide, ?_⟩
    intro x
    fin_cases x <;> decide
  · subst S; subst T
    refine ⟨1, by decide, ?_⟩
    intro x
    simp
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    exfalso
    simp at hcard
  · subst S; subst T
    refine ⟨1, by decide, ?_⟩
    intro x
    simp

end OMA.S_wp_babai_s_problem

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  exact exists_mul_of_classification (card_eq_of_iso f hf)
    (symmetric_eq S hS sS) (symmetric_eq T hT sT)
