import OMAStatements.S_mo_460148

noncomputable section

open scoped BigOperators TensorProduct

namespace OMA.P_mo_460148

open S_mo_460148

theorem subquotientMk_surjective {V : Type} [AddCommGroup V] [Module ℚ V]
    {U : Submodule ℚ V} (W : Submodule ℚ U) : Function.Surjective (subquotientMk W) :=
  W.mkQ_surjective

theorem karoubiD_mkQ (x : A) : karoubiD (algebraCommutators.mkQ x) =
    formClass (universalD x) := rfl

theorem derivation_rule (D : Der) (x y : A) :
    D.1 (x * y) = D.1 x * y + x * D.1 y := D.2 x y

@[simp] theorem traceAction_mkQ (D : Der) (x : A) :
    traceAction D (algebraCommutators.mkQ x) = algebraCommutators.mkQ (D.1 x) := rfl

private def e (i j : Fin 2) : A := Matrix.single i j 1

private theorem e_mul (i j k l : Fin 2) : e i j * e k l = if j = k then e i l else 0 := by
  by_cases h : j = k
  · subst k
    simp [e]
  · simp [e, h]

private theorem matrix_units (x : A) :
    x = x 0 0 • e 0 0 + x 0 1 • e 0 1 + x 1 0 • e 1 0 + x 1 1 • e 1 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [e, Matrix.add_apply]

private theorem units_sum (x : A) :
    x - (x.trace / 2) • (1 : A) =
      x 0 1 • e 0 1 + x 1 0 • e 1 0 + ((x 0 0 - x 1 1) / 2) • (e 0 0 - e 1 1) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [e, Matrix.single_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.trace, Fin.sum_univ_two] <;> ring

private theorem commutator_units :
    e 0 0 * e 0 1 - e 0 1 * e 0 0 = e 0 1 ∧
    e 1 1 * e 1 0 - e 1 0 * e 1 1 = e 1 0 ∧
    e 0 1 * e 1 0 - e 1 0 * e 0 1 = e 0 0 - e 1 1 := by
  norm_num [e_mul]

private theorem commutator_mem (x y : A) : x * y - y * x ∈ algebraCommutators :=
  Submodule.subset_span ⟨x, y, rfl⟩

private theorem zero_trace_part (x : A) : x - (x.trace / 2) • (1 : A) ∈ algebraCommutators := by
  obtain ⟨h₁, h₂, h₃⟩ := commutator_units
  rw [units_sum, ← h₁, ← h₂, ← h₃]
  exact algebraCommutators.add_mem
    (algebraCommutators.add_mem (algebraCommutators.smul_mem _ (commutator_mem _ _))
      (algebraCommutators.smul_mem _ (commutator_mem _ _)))
    (algebraCommutators.smul_mem _ (commutator_mem _ _))

private theorem scalar_class (x : A) :
    algebraCommutators.mkQ x = (x.trace / 2) • algebraCommutators.mkQ (1 : A) := by
  apply sub_eq_zero.mp
  rw [← map_smul, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero algebraCommutators).mpr (zero_trace_part x)

private def traceClass : TraceSpace →ₗ[ℚ] ℚ :=
  algebraCommutators.liftQ ((1 / 2 : ℚ) • Matrix.traceLinearMap (Fin 2) ℚ ℚ) <| by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.smul_apply, Matrix.traceLinearMap_apply,
      Matrix.trace_sub, Matrix.trace_mul_comm x y, sub_self, smul_zero]

private theorem traceClass_apply (x : A) : traceClass (algebraCommutators.mkQ x) = x.trace / 2 := by
  change (1 / 2 : ℚ) * x.trace = x.trace / 2
  ring

private theorem traceClass_bijective : Function.Bijective traceClass := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := algebraCommutators.mkQ_surjective x
    obtain ⟨y, rfl⟩ := algebraCommutators.mkQ_surjective y
    rw [traceClass_apply, traceClass_apply] at h
    rw [scalar_class x, scalar_class y, h]
  · intro r
    refine ⟨algebraCommutators.mkQ (r • (1 : A)), ?_⟩
    rw [traceClass_apply, Matrix.trace_smul, Matrix.trace_one]
    change r * 2 / 2 = r
    ring

private theorem karoubiD_zero (v : TraceSpace) : karoubiD v = 0 := by
  obtain ⟨x, rfl⟩ := algebraCommutators.mkQ_surjective v
  have h : universalD (1 : A) = 0 := by
    apply Subtype.ext
    change (1 : A) ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] (1 : A) = 0
    exact sub_self _
  rw [scalar_class x, map_smul, karoubiD_mkQ, h, map_zero, smul_zero]

private def innerMap : A →ₗ[ℚ] Der :=
  ((LinearMap.mul ℚ A) - (LinearMap.mul ℚ A).flip).codRestrict associativeDerivations <| by
    intro a x y
    change a * (x * y) - (x * y) * a = (a * x - x * a) * y + x * (a * y - y * a)
    noncomm_ring

private theorem inner_apply (a x : A) : (innerMap a).1 x = a * x - x * a := rfl

private theorem inner_one : innerMap (1 : A) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (1 : A) * x - x * 1 = 0
  simp

private theorem inner_bracket (a b : A) :
    innerMap (a * b - b * a) = derivationBracket (innerMap a) (innerMap b) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (innerMap (a * b - b * a)).1 x =
    (innerMap a).1 ((innerMap b).1 x) - (innerMap b).1 ((innerMap a).1 x)
  simp only [inner_apply]
  noncomm_ring

private theorem inner_surjective : Function.Surjective innerMap := by
  intro D
  let m := ∑ i : Fin 2, D.1 (e i 0) * e 0 i
  have hid : ∑ i : Fin 2, e i 0 * e 0 i = (1 : A) := by
    rw [Fin.sum_univ_two]
    simp only [e_mul, ↓reduceIte]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [e, Matrix.single_apply, Matrix.one_apply, Matrix.add_apply]
  have hm (k l : Fin 2) : m * e k l = D.1 (e k 0) * e 0 l := by
    calc
      m * e k l = ∑ i : Fin 2, D.1 (e i 0) * (e 0 i * e k l) := by
        rw [show m = ∑ i : Fin 2, D.1 (e i 0) * e 0 i from rfl, Finset.sum_mul]
        simp only [mul_assoc]
      _ = ∑ i : Fin 2, if i = k then D.1 (e k 0) * e 0 l else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = k
        · subst i; simp [e_mul]
        · simp [e_mul, hi]
      _ = _ := by simp
  have hEm (k l : Fin 2) : e k l * m = D.1 (e k 0) * e 0 l - D.1 (e k l) := by
    calc
      e k l * m = ∑ i : Fin 2, (e k l * D.1 (e i 0)) * e 0 i := by
        rw [show m = ∑ i : Fin 2, D.1 (e i 0) * e 0 i from rfl, Finset.mul_sum]
        simp only [mul_assoc]
      _ = ∑ i : Fin 2, ((if l = i then D.1 (e k 0) else 0) * e 0 i -
          D.1 (e k l) * (e i 0 * e 0 i)) := by
        apply Finset.sum_congr rfl
        intro i _
        have h : e k l * D.1 (e i 0) = D.1 (e k l * e i 0) - D.1 (e k l) * e i 0 := by
          rw [derivation_rule]
          abel
        rw [h, e_mul, sub_mul, mul_assoc]
        by_cases hi : l = i <;> simp [hi]
      _ = D.1 (e k 0) * e 0 l - D.1 (e k l) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hid, mul_one]
        congr 1
        calc
          (∑ i : Fin 2, (if l = i then D.1 (e k 0) else 0) * e 0 i) =
              ∑ i : Fin 2, if i = l then D.1 (e k 0) * e 0 l else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i = l
            · subst i; simp
            · simp [hi, Ne.symm hi]
          _ = _ := by simp
  have hunit (k l : Fin 2) : (innerMap m).1 (e k l) = D.1 (e k l) := by
    rw [inner_apply, hm, hEm]
    abel
  refine ⟨m, Subtype.ext (LinearMap.ext fun x => ?_)⟩
  let z := x 0 0 • e 0 0 + x 0 1 • e 0 1 + x 1 0 • e 1 0 + x 1 1 • e 1 1
  have hx : x = z := matrix_units x
  calc
    (innerMap m).1 x = (innerMap m).1 z := congrArg (innerMap m).1 hx
    _ = D.1 z := by simp only [z, map_add, map_smul, hunit]
    _ = D.1 x := congrArg D.1 hx.symm

private theorem traceAction_zero (D : Der) (v : TraceSpace) : traceAction D v = 0 := by
  obtain ⟨a, rfl⟩ := inner_surjective D
  obtain ⟨x, rfl⟩ := algebraCommutators.mkQ_surjective v
  rw [traceAction_mkQ, inner_apply]
  exact (Submodule.Quotient.mk_eq_zero algebraCommutators).mpr (commutator_mem a x)

private theorem cocycle_zero (c : oneCocycles) : c = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro D
  change c.1 D = 0
  obtain ⟨a, rfl⟩ := inner_surjective D
  let f := c.1.comp innerMap
  change f a = 0
  have hcomm (x y : A) : f (x * y - y * x) = 0 := by
    change c.1 (innerMap (x * y - y * x)) = 0
    rw [inner_bracket, c.2 (innerMap x) (innerMap y), traceAction_zero, traceAction_zero, sub_self]
  have hone : f (1 : A) = 0 := by
    change c.1 (innerMap 1) = 0
    rw [inner_one, map_zero]
  obtain ⟨h₁, h₂, h₃⟩ := commutator_units
  have h := congrArg f (units_sum a)
  rw [← h₁, ← h₂, ← h₃] at h
  simpa only [map_sub, map_smul, map_add, hcomm, hone, smul_zero, sub_zero, add_zero] using h

private theorem lieH1_subsingleton : Subsingleton LieH1 := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := subquotientMk_surjective (U := oneCocycles) (LinearMap.range zeroCochainDifferential) x
  obtain ⟨y, rfl⟩ := subquotientMk_surjective (U := oneCocycles) (LinearMap.range zeroCochainDifferential) y
  rw [cocycle_zero x, cocycle_zero y]

theorem solution : type_of% @S_mo_460148.main := by
  constructor
  · refine ⟨LinearEquiv.ofBijective (traceClass.comp karoubiD.ker.subtype) ⟨?_, ?_⟩⟩
    · intro x y h
      exact Subtype.ext (traceClass_bijective.1 h)
    · intro q
      obtain ⟨v, hv⟩ := traceClass_bijective.2 q
      exact ⟨⟨v, karoubiD_zero v⟩, hv⟩
  · intro V _ _ h
    obtain ⟨f⟩ := h
    have h := lieH1_subsingleton.elim (f.symm (0, 0)) (f.symm (0, 1))
    exact (zero_ne_one : (0 : ℚ) ≠ 1) (congrArg (fun p : V × ℚ => p.2) (f.symm.injective h))

end OMA.P_mo_460148

theorem OMA.solution : type_of% @OMA.S_mo_460148.main := OMA.P_mo_460148.solution
