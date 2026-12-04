import OMAStatements.S_mo_354302

-- Problem: Does the cardinality of coordinate projections of the rational points of affine varieties over finite fields also tend to $\infty$?
-- Upstream: formal-conjectures statements/mo-354302.lean:0 (declaration OMA.S_mo_354302.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨⟨MvPolynomial.X 0, ?_, ?_⟩, ?_⟩
  · intro K _
    rw [MvPolynomial.map_X]
    exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).mpr MvPolynomial.X_prime
  · intro p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    have hpts : OMA.S_mo_354302.points p (MvPolynomial.X 0) = {x : Fin 2 → ZMod p | x 0 = 0} := by
      ext x
      simp [OMA.S_mo_354302.points]
    have h0 : OMA.S_mo_354302.project p (MvPolynomial.X 0) 0 = {0} := by
      ext a
      simp only [OMA.S_mo_354302.project, hpts, Set.mem_image, Set.mem_setOf_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro ha
        exact ⟨fun _ => 0, rfl, ha.symm⟩
    have h1 : OMA.S_mo_354302.project p (MvPolynomial.X 0) 1 = Set.univ := by
      ext a
      simp only [OMA.S_mo_354302.project, hpts, Set.mem_image, Set.mem_setOf_eq, Set.mem_univ,
        iff_true]
      exact ⟨![0, a], rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hpts]
      let e : {x : Fin 2 → ZMod p | x 0 = 0} ≃ ZMod p :=
        { toFun := fun x => x.1 1
          invFun := fun a => ⟨![0, a], rfl⟩
          left_inv := by
            rintro ⟨x, hx⟩
            apply Subtype.ext
            funext i
            fin_cases i
            · exact hx.symm
            · rfl
          right_inv := fun a => rfl }
      rw [Nat.card_congr e, Nat.card_zmod]
    · rw [h0]
      simp
    · rw [h1, Nat.card_congr (Equiv.Set.univ _), Nat.card_zmod]
  · intro n K _ S
    rw [← Nat.card_pi]
    refine Nat.card_le_card_of_injective
      (fun (s : S) (i : Fin n) => (⟨s.1 i, s.1, s.2, rfl⟩ : ((fun x => x i) '' S))) ?_
    intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hab i)
