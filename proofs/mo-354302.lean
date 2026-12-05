import OMAStatements.S_mo_354302

/-!
# Solution for MathOverflow 354302

We resolve both parts of `OMA.S_mo_354302.main` directly:
1. Taking the polynomial `f = MvPolynomial.X 0 ∈ ℤ[X₀, X₁]`, its image in `K[X₀, X₁]`
   generates a prime ideal for every field `K`, while over `ZMod p` for prime `p`
   the zero set `{x | x 0 = 0}` has cardinality `p`, its first coordinate projection
   is `{0}` of cardinality `1`, and its second coordinate projection is all of `ZMod p`
   of cardinality `p`.
2. For any finite type `K` and subset `S ⊆ (Fin n → K)`, the coordinate evaluation map
   embeds `S` injectively into the product `∀ i, π_i(S)` of its coordinate projections,
   giving `Nat.card S ≤ ∏ i, Nat.card (π_i(S))`.
-/

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_354302.main := by
  refine ⟨⟨MvPolynomial.X 0, ?_, ?_⟩, ?_⟩
  · intro K _
    rw [MvPolynomial.map_X]
    refine Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0) |>.mpr ?_
    let e := (MvPolynomial.finSuccEquiv K 1).toRingEquiv
    have hX : e (MvPolynomial.X 0) = Polynomial.X := by
      simp [e, MvPolynomial.finSuccEquiv_X_zero]
    have hXsymm : e.symm Polynomial.X = MvPolynomial.X 0 := by
      rw [← hX, e.symm_apply_apply]
    refine ⟨MvPolynomial.X_ne_zero 0, ?_, ?_⟩
    · intro hu
      exact Polynomial.prime_X.not_isUnit (hX ▸ hu.map e.toMonoidHom)
    · intro a b hab
      have hab' : Polynomial.X ∣ e a * e b := by
        rw [← hX, ← map_mul]
        exact map_dvd e hab
      rcases Polynomial.prime_X.dvd_or_dvd hab' with ha | hb
      · left
        simpa [hXsymm] using map_dvd e.symm ha
      · right
        simpa [hXsymm] using map_dvd e.symm hb
  · intro p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    have hpts : OMA.S_mo_354302.points p (MvPolynomial.X 0) = {x : Fin 2 → ZMod p | x 0 = 0} := by
      ext x
      simp [OMA.S_mo_354302.points]
    have hcard_zmod : Nat.card (ZMod p) = p := by
      rw [Nat.card_eq_fintype_card, ZMod.card p]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpts]
      have e : ↥{x : Fin 2 → ZMod p | x 0 = 0} ≃ ZMod p :=
        { toFun := fun x => x.1 1
          invFun := fun y => ⟨![0, y], by simp⟩
          left_inv := fun x => by
            ext i
            fin_cases i
            · exact x.2.symm
            · rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, hcard_zmod]
    · have hproj0 : OMA.S_mo_354302.project p (MvPolynomial.X 0) 0 = {0} := by
        ext y
        simp only [OMA.S_mo_354302.project, hpts, Set.mem_image, Set.mem_ofPred_eq,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · rintro rfl
          exact ⟨![0, 0], by simp, by simp⟩
      rw [hproj0]
      simp
    · have hproj1 : OMA.S_mo_354302.project p (MvPolynomial.X 0) 1 = Set.univ := by
        ext y
        simp only [OMA.S_mo_354302.project, hpts, Set.mem_image, Set.mem_ofPred_eq,
          Set.mem_univ, iff_true]
        exact ⟨![0, y], by simp, by simp⟩
      rw [hproj1, Nat.card_coe_set_eq, Set.ncard_univ, hcard_zmod]
  · intro n K _ S
    let φ : ↥S → ∀ i : Fin n, ↥((fun x => x i) '' S) :=
      fun x i => ⟨x.1 i, x.1, x.2, rfl⟩
    have hφ : Function.Injective φ := by
      intro x y hxy
      ext i
      exact congrArg Subtype.val (congrFun hxy i)
    calc
      Nat.card ↥S ≤ Nat.card (∀ i : Fin n, ↥((fun x => x i) '' S)) :=
        Nat.card_le_card_of_injective φ hφ
      _ = ∏ i : Fin n, Nat.card ↥((fun x => x i) '' S) := Nat.card_pi
