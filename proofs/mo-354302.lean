import OMAStatements.S_mo_354302

namespace OMA.P_mo_354302

open OMA.S_mo_354302

theorem solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨MvPolynomial.X 0, ?_, ?_⟩
    · intro K _
      have hmap : MvPolynomial.map (Int.castRingHom K) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) =
          MvPolynomial.X 0 := by simp
      rw [hmap]
      -- Transport Polynomial.prime_X via MvPolynomial.finSuccEquiv K 1
      let e := MvPolynomial.finSuccEquiv K 1
      have hX : e (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by
        simp [e, MvPolynomial.finSuccEquiv_X_zero]
      have hprime_poly : Prime (Polynomial.X : Polynomial (MvPolynomial (Fin 1) K)) :=
        Polynomial.prime_X
      have hprime : Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
        rw [← MulEquiv.prime_iff e.toRingEquiv.toMulEquiv]
        change Prime (e (MvPolynomial.X 0))
        rw [hX]
        exact hprime_poly
      exact (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    · intro p hp
      have : Fact p.Prime := ⟨hp⟩
      have hpts : points p (MvPolynomial.X 0) = {x : Fin 2 → ZMod p | x 0 = 0} := by
        ext x
        simp [points]
      have heq1 : {x : Fin 2 → ZMod p | x 0 = 0} ≃ ZMod p :=
        { toFun := fun x => x.val 1
          invFun := fun y => ⟨![0, y], rfl⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            ext i
            fin_cases i
            · exact hx.symm
            · rfl
          right_inv := fun _ => rfl }
      have hcard_pts : Nat.card (points p (MvPolynomial.X 0)) = p := by
        rw [hpts, Nat.card_congr heq1, Nat.card_eq_fintype_card, ZMod.card p]
      have hproj0 : project p (MvPolynomial.X 0) 0 = {0} := by
        ext y
        simp only [project, hpts, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx0, rfl⟩
          exact hx0
        · rintro rfl
          exact ⟨![0, 0], rfl, rfl⟩
      have hcard_proj0 : Nat.card (project p (MvPolynomial.X 0) 0) = 1 := by
        rw [hproj0]
        simp
      have hproj1 : project p (MvPolynomial.X 0) 1 = Set.univ := by
        ext y
        simp only [project, hpts, Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨![0, y], rfl, rfl⟩
      have hcard_proj1 : Nat.card (project p (MvPolynomial.X 0) 1) = p := by
        rw [hproj1, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card p]
      exact ⟨hcard_pts, hcard_proj0, hcard_proj1⟩
  · intro n K _ S
    classical
    let P : Set (Fin n → K) := Set.pi Set.univ fun i => (fun x => x i) '' S
    have hsub : S ⊆ P := fun x hx i _ => ⟨x, hx, rfl⟩
    have hle : Nat.card S ≤ Nat.card P := by
      have : Finite P := Subtype.finite
      exact Nat.card_mono (Set.toFinite P) hsub
    have hP : Nat.card P = ∏ i : Fin n, Nat.card ((fun x => x i) '' S) := by
      let e : P ≃ ((i : Fin n) → ((fun x => x i) '' S)) :=
        { toFun := fun ⟨x, hx⟩ i => ⟨x i, hx i (Set.mem_univ i)⟩
          invFun := fun f => ⟨fun i => (f i).val, fun i _ => (f i).property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_pi]
    exact hle.trans_eq hP

end OMA.P_mo_354302

theorem OMA.solution : type_of% @OMA.S_mo_354302.main :=
  OMA.P_mo_354302.solution
