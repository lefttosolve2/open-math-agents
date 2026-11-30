import OMAStatements.S_mo_354302

open OMA.S_mo_354302
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  classical
  constructor
  · refine ⟨MvPolynomial.X 0, ?_, ?_⟩
    · intro K _
      simp only [MvPolynomial.map_X]
      apply Ideal.isPrime_span_singleton_of_prime
      rw [← MulEquiv.prime_iff (MvPolynomial.finSuccEquiv K 1).toRingEquiv.toMulEquiv]
      change Prime ((MvPolynomial.finSuccEquiv K 1) (MvPolynomial.X 0))
      rw [MvPolynomial.finSuccEquiv_X_zero]
      exact Polynomial.prime_X
    · intro p hp
      let : Fact p.Prime := ⟨hp⟩
      let f : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
      have point (x : Fin 2 → ZMod p) : x ∈ points p f ↔ x 0 = 0 := by
        simp [points, f]
      have e : points p f ≃ ZMod p :=
        { toFun := fun x => x.val 1
          invFun := fun z => ⟨![0, z], (point _).mpr rfl⟩
          left_inv := by
            intro x
            apply Subtype.ext
            funext i
            fin_cases i
            · exact ((point _).mp x.property).symm
            · rfl
          right_inv := fun _ => rfl }
      have h0 : project p f 0 = {0} := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (point _).mp hx
        · intro hz
          have hz' : z = 0 := hz
          exact ⟨![0, 0], (point _).mpr rfl, hz'.symm⟩
      have h1 : project p f 1 = Set.univ := by
        ext z
        exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨![0, z], (point _).mpr rfl, rfl⟩⟩
      change Nat.card (points p f) = p ∧ Nat.card (project p f 0) = 1 ∧
        Nat.card (project p f 1) = p
      rw [Nat.card_congr e, h0, h1]
      simp [Nat.card_eq_fintype_card, ZMod.card]
  · intro n K _ S
    let e : S ↪ (∀ i : Fin n, (fun x => x i) '' S) :=
      ⟨fun x i => ⟨x.val i, Set.mem_image_of_mem _ x.property⟩, by
        intro x y h
        exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))⟩
    have hc := Nat.card_le_card_of_injective e e.injective
    rwa [Nat.card_pi] at hc
