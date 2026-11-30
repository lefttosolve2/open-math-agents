import OMAStatements.S_mo_336103

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- 3 works: if |X| >= 4 then |X| + |X| > 6 = |S_3|, so X * X = S_3 and hence X * X * X = S_3.
-- Nothing smaller works: the three transpositions generate S_3, but a product of three
-- transpositions is odd, so the identity is not in X * X * X.

open Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  refine ⟨?_, ?_⟩
  · intro X hX _
    have hXX : X * X = Finset.univ := by
      ext g
      simp only [Finset.mem_univ, iff_true]
      have hu : (X.image (fun b => g * b⁻¹)).card = X.card :=
        Finset.card_image_of_injective _ (fun b c h => by simpa using h)
      have h6 : (Finset.univ : Finset (Perm (Fin 3))).card = 6 := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
      obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
        (Finset.subset_univ X) (Finset.subset_univ (X.image (fun b => g * b⁻¹)))
        (by rw [hu, h6]; omega)
      rw [Finset.mem_inter, Finset.mem_image] at ha
      obtain ⟨haX, b, hbX, rfl⟩ := ha
      exact Finset.mem_mul.2 ⟨g * b⁻¹, haX, b, hbX, by group⟩
    ext g
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨x, hx⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
    rw [hXX]
    exact Finset.mem_mul.2 ⟨g * x⁻¹, Finset.mem_univ _, x, hx, by group⟩
  · intro t ht
    by_contra hlt
    push Not at hlt
    let X : Finset (Perm (Fin 3)) := {swap 1 2, swap 0 1, swap 0 2}
    have hcard : X.card = 3 := by decide
    have hcl : Subgroup.closure (X : Set (Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff, ← Perm.closure_isSwap]
      apply Subgroup.closure_mono
      rintro σ ⟨x, y, hxy, rfl⟩
      rw [Finset.mem_coe]
      fin_cases x <;> fin_cases y <;> simp_all <;> decide
    have hs : ∀ σ ∈ X, Perm.sign σ = -1 := by
      intro σ hσ
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl <;> rw [Perm.sign_swap (by decide)]
    clear_value X
    have h1 : (1 : Perm (Fin 3)) ∉ X * X * X := by
      intro h
      obtain ⟨ab, hab, c, hc, e⟩ := Finset.mem_mul.1 h
      obtain ⟨a, ha, b, hb, hab'⟩ := Finset.mem_mul.1 hab
      have e2 := congrArg Perm.sign e
      rw [← hab', map_mul, map_mul, hs a ha, hs b hb, hs c hc, map_one] at e2
      exact absurd e2 (by decide)
    exact h1 ((ht X (by omega) hcl) ▸ Finset.mem_univ _)
