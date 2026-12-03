import OMAStatements.S_mo_354302

open OMA.S_mo_354302 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  classical
  constructor
  · refine ⟨X 0, ?_, ?_⟩
    · intro K _
      rw [MvPolynomial.map_X, Ideal.span_singleton_prime (X_ne_zero 0)]
      apply (MulEquiv.prime_iff (p := (X 0 : MvPolynomial (Fin 2) K)) (finSuccEquiv K 1)).mp
      simpa only [AlgEquiv.coe_ringEquiv, finSuccEquiv_X_zero] using
        (Polynomial.prime_X : Prime (Polynomial.X : Polynomial (MvPolynomial (Fin 1) K)))
    · intro p hp
      let F := ZMod p
      have hp0 (x : Fin 2 → F) : x ∈ points p (X 0) ↔ x 0 = 0 := by
        change MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom F) (X 0)) = 0 ↔ _
        rw [MvPolynomial.map_X, eval_X]
      let f (v : F) : Fin 2 → F := ![0,v]
      have hf (v : F) : f v ∈ points p (X 0) := (hp0 _).mpr rfl
      let e : points p (X 0) ≃ F := {
        toFun x := x.val 1
        invFun v := ⟨f v,hf v⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext i
          fin_cases i
          · exact ((hp0 _).mp x.property).symm
          · rfl
        right_inv := fun _ => rfl }
      have h₀ : project p (X 0) 0 = ({0} : Set F) := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact (hp0 y).mp hy
        · intro hx
          have hx' : x = 0 := hx
          exact ⟨f 0,hf 0,hx'.symm⟩
      have h₁ : project p (X 0) 1 = (Set.univ : Set F) := by
        apply Set.eq_univ_of_forall
        intro x
        exact ⟨f x,hf x,rfl⟩
      refine ⟨(Nat.card_congr e).trans (Nat.card_zmod p), ?_, ?_⟩
      · rw [h₀, Nat.card_unique]
      · rw [h₁, Nat.card_congr (Equiv.Set.univ F), Nat.card_zmod]
  · intro n K _ S
    let T (i : Fin n) := ((fun x : Fin n → K => x i) '' S)
    let f (x : S) (i : Fin n) : T i := ⟨x.val i, ⟨x.val,x.property,rfl⟩⟩
    have hf : Function.Injective f := fun x y h => Subtype.ext
      (funext fun i => congrArg (fun z : ∀ i, T i => (z i).val) h)
    exact (Nat.card_le_card_of_injective f hf).trans_eq Nat.card_pi
