import OMAStatements.S_mo_354302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨⟨MvPolynomial.X 0, ?_, ?_⟩, ?_⟩
  · intro K _
    rw [MvPolynomial.map_X]
    exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)).2 MvPolynomial.X_prime
  · intro p hp
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hpts : OMA.S_mo_354302.points p (MvPolynomial.X 0)
        = {x : Fin 2 → ZMod p | x 0 = 0} := by
      ext x
      simp [OMA.S_mo_354302.points]
    have h0 : OMA.S_mo_354302.project p (MvPolynomial.X 0) 0 = {(0 : ZMod p)} := by
      ext y
      simp only [OMA.S_mo_354302.project, hpts, Set.mem_image, Set.mem_setOf_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨fun _ => 0, rfl, hy.symm⟩
    have h1 : OMA.S_mo_354302.project p (MvPolynomial.X 0) 1 = Set.univ := by
      ext y
      simp only [OMA.S_mo_354302.project, hpts, Set.mem_image, Set.mem_setOf_eq,
        Set.mem_univ, iff_true]
      exact ⟨![0, y], rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hpts]
      have e : {x : Fin 2 → ZMod p | x 0 = 0} ≃ ZMod p :=
        { toFun := fun x => x.1 1
          invFun := fun y => ⟨![0, y], rfl⟩
          left_inv := by
            intro x
            apply Subtype.ext
            funext i
            fin_cases i
            · exact x.2.symm
            · rfl
          right_inv := by
            intro y
            rfl }
      rw [Nat.card_congr e, Nat.card_zmod]
    · rw [h0]
      simp
    · rw [h1]
      rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_zmod]
  · intro n K _ S
    let φ : S → (∀ i : Fin n, ((fun x : Fin n → K => x i) '' S)) :=
      fun x i => ⟨x.1 i, ⟨x.1, x.2, rfl⟩⟩
    have hφ : Function.Injective φ := by
      intro x y h
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun h i)
    have h := Nat.card_le_card_of_injective φ hφ
    rw [Nat.card_pi] at h
    exact h
