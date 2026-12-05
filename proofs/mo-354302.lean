import OMAStatements.S_mo_354302

open OMA.S_mo_354302

namespace OMA.P_mo_354302

lemma points_eq (p : ℕ) : points p (MvPolynomial.X 0) = {x : Fin 2 → ZMod p | x 0 = 0} := by
  ext x; simp [points]

end OMA.P_mo_354302

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨⟨MvPolynomial.X 0, ?_, ?_⟩, ?_⟩
  · intro K _
    rw [MvPolynomial.map_X, Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)]
    exact MvPolynomial.X_prime
  · intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    have e : {x : Fin 2 → ZMod p | x 0 = 0} ≃ ZMod p :=
      { toFun := fun x => x.1 1
        invFun := fun a => ⟨![0, a], by simp⟩
        left_inv := by
          rintro ⟨x, hx⟩
          apply Subtype.ext
          funext i
          fin_cases i
          · simpa using hx.symm
          · simp
        right_inv := by intro a; simp }
    have h0 : project p (MvPolynomial.X 0) 0 = {0} := by
      ext a
      simp only [project, OMA.P_mo_354302.points_eq, Set.mem_image, Set.mem_setOf_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro rfl; exact ⟨fun _ => 0, rfl, rfl⟩
    have h1 : project p (MvPolynomial.X 0) 1 = Set.univ := by
      ext a
      simp only [project, OMA.P_mo_354302.points_eq, Set.mem_image, Set.mem_setOf_eq,
        Set.mem_univ, iff_true]
      exact ⟨![0, a], by simp, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [OMA.P_mo_354302.points_eq, Nat.card_congr e, Nat.card_zmod]
    · rw [h0]; simp
    · rw [h1, Nat.card_congr (Equiv.Set.univ _), Nat.card_zmod]
  · intro n K _ S
    rw [← Nat.card_pi]
    refine Nat.card_le_card_of_injective
      (fun (x : S) (i : Fin n) => (⟨x.1 i, ⟨x.1, x.2, rfl⟩⟩ : ((fun x => x i) '' S))) ?_
    intro x y hxy
    apply Subtype.ext
    funext i
    have := congrFun hxy i
    exact congrArg Subtype.val this
