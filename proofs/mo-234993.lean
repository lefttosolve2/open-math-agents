import OMAStatements.S_mo_234993

open OMA.S_mo_234993

private theorem primeZeroClass {M N : Type} [CommMonoidWithZero M] [MonoidWithZero N] [IsCancelMulZero N]
    [Nontrivial N] (f : M →*₀ N) : PrimeIdeal {x | f x = 0} := by
  refine ⟨map_zero f, by simp, ?_⟩
  intro x y
  change f (x * y) = 0 ↔ f x = 0 ∨ f y = 0
  rw [map_mul, mul_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_234993.main := by
  classical
  intro M _
  refine ⟨fun N _ _ _ f => primeZeroClass f, ?_, ?_⟩
  · intro P
    constructor
    · rintro ⟨h0, h1, hm⟩
      let χ : M →*₀ ZMod 2 :=
        { toFun := fun x => if x ∈ P then 0 else 1
          map_zero' := by simp [h0]
          map_one' := by simp [h1]
          map_mul' := by
            intro x y
            by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [hm, hx, hy] }
      refine ⟨χ, ?_⟩
      intro x
      change (if x ∈ P then 0 else 1 : ZMod 2) = 0 ↔ x ∈ P
      by_cases hx : x ∈ P <;> simp [hx]
    · rintro ⟨χ, hχ⟩
      have he : {x | χ x = 0} = P := Set.ext hχ
      rw [← he]
      exact primeZeroClass χ
  · let π : (ZMod 2 × ZMod 2) →*₀ ZMod 2 :=
      { toFun := Prod.fst, map_zero' := rfl, map_one' := rfl, map_mul' := fun _ _ => rfl }
    refine ⟨{x | π x = 0}, primeZeroClass π, (1, 0), (1, 0), (1, 1), ?_⟩
    change (1 : ZMod 2) ≠ 0 ∧ (1 : ZMod 2) ≠ 0 ∧ (1 : ZMod 2) ≠ 0 ∧
      (1, 0) ≠ ((1, 1) : ZMod 2 × ZMod 2) ∧
      ((1, 0) : ZMod 2 × ZMod 2) * (1, 0) = (1, 0) * (1, 1)
    decide
