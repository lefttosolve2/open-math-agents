import OMAStatements.S_mo_401265

open scoped LaurentSeries

theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _
  let K := k⸨X⸩
  let x : K := HahnSeries.single 1 1
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x) hp.out.pos
  refine ⟨a, ha, ?_⟩
  let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
  letI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let z : L := ⟨a, IntermediateField.mem_adjoin_simple_self K a⟩
  have hz : z ^ p = algebraMap K L x := Subtype.ext ha
  change ¬ ∃ D : Derivation ℤ L L, ∀ f : K,
    D (algebraMap K L f) = algebraMap K L (LaurentSeries.hasseDeriv k 1 f)
  intro he
  obtain ⟨D, hD⟩ := he
  have hzero : D (z ^ p) = 0 := by
    rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]
  have hderiv : LaurentSeries.hasseDeriv k 1 x = 1 := by
    change LaurentSeries.hasseDeriv k 1 (HahnSeries.single 1 1) = HahnSeries.single 0 1
    simp
  rw [hz, hD, hderiv, map_one] at hzero
  exact one_ne_zero hzero
