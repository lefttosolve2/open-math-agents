import OMAStatements.S_mo_401265

open scoped LaurentSeries

theorem OMA.solution : type_of% @OMA.S_mo_401265.main := by
  intro k _ _ p hp _
  let K := k⸨X⸩
  let x : K := HahnSeries.single 1 1
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) x) hp.out.pos
  refine ⟨a, ha, ?_⟩
  let L := IntermediateField.adjoin K {a}
  let y : L := ⟨a, IntermediateField.subset_adjoin K _ (Set.mem_singleton a)⟩
  have hy : y^p = algebraMap K L x := by
    apply Subtype.ext
    exact ha
  change ¬ ∃ D : Derivation ℤ L L, ∀ f : K,
    D (algebraMap K L f) = algebraMap K L (LaurentSeries.hasseDeriv k 1 f)
  rintro ⟨D,hD⟩
  have hchar : (p : L) = 0 := by
    have h0 : (p : k) = 0 := CharP.cast_eq_zero k p
    have hm := congrArg (fun t : k => algebraMap K L (algebraMap k K t)) h0
    simpa only [map_natCast, map_zero] using hm
  have hzero : D (y^p) = 0 := by
    rw [D.leibniz_pow, nsmul_eq_mul, hchar, zero_mul]
  have hdx : LaurentSeries.hasseDeriv k 1 x = 1 := by
    simp [x]
  rw [hy, hD x, hdx, map_one] at hzero
  exact one_ne_zero hzero
