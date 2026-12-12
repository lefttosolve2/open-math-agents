import OMAStatements.S_mo_396568
open scoped TensorProduct PowerSeries Pointwise

namespace OMA.S_mo_396568

open PowerSeries

noncomputable section

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

local instance : Module k⟦X⟧ A⟦X⟧ := seriesModule k A

private theorem q0 (g : k⟦X⟧) (p : A⟦X⟧) :
    g • p = PowerSeries.map (algebraMap k A) g * p :=
  rfl

local instance : IsScalarTower k k⟦X⟧ A⟦X⟧ where
  smul_assoc c g p := by
    rw [PowerSeries.smul_eq_C_mul, q0]
    rw [map_mul, PowerSeries.map_C, mul_assoc, ← PowerSeries.algebraMap_apply, ← Algebra.smul_def]
    rfl

private def q1 : A →ₗ[k] A⟦X⟧ where
  toFun := C
  map_add' := map_add C
  map_smul' c a := by
    rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply, map_mul]
    rfl

private def q2 : k⟦X⟧ ⊗[k] A →ₗ[k⟦X⟧] A⟦X⟧ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun g => g • q1
      map_add' := fun g h => add_smul g h q1
      map_smul' := fun c g => smul_assoc c g q1 }

private theorem q3 (j : ℕ) (g : k⟦X⟧) (a : A) :
    coeff j (q2 (g ⊗ₜ[k] a)) = coeff j g • a := by
  change coeff j (g • C a) = _
  rw [q0, coeff_mul_C, coeff_map, Algebra.smul_def]

private abbrev q4 (k : Type*) [CommRing k] : Ideal k⟦X⟧ :=
  Ideal.span {PowerSeries.X}

private theorem q5 {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    (n : ℕ) (x : M) :
    x ∈ (q4 k ^ n • ⊤ : Submodule k⟦X⟧ M) ↔
      ∃ y : M, (PowerSeries.X : k⟦X⟧) ^ n • y = x := by
  unfold q4
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

private theorem q6 (n : ℕ) (p : A⟦X⟧) :
    p ∈ (q4 k ^ n • ⊤ : Submodule k⟦X⟧ A⟦X⟧) ↔
      ∀ j < n, coeff j p = 0 := by
  rw [q5]
  constructor
  · rintro ⟨q, rfl⟩ j hj
    simp [q0, map_pow, PowerSeries.map_X, coeff_X_pow_mul', Nat.not_le.mpr hj]
  · intro hp
    refine ⟨PowerSeries.mk (fun j => coeff (j + n) p), ?_⟩
    have ht : trunc n p = 0 := by
      ext j
      rw [coeff_trunc]
      split_ifs with hj
      · simpa using hp j hj
      · simp
    simpa [q0, map_pow, PowerSeries.map_X, ht] using
      (eq_X_pow_mul_shift_add_trunc n p).symm

private def q7 (n : ℕ) (p : A⟦X⟧) : k⟦X⟧ ⊗[k] A :=
  ∑ j ∈ Finset.range n, ((PowerSeries.X : k⟦X⟧) ^ j) ⊗ₜ[k] (coeff j p)

private theorem q8 (n : ℕ) (p q : A⟦X⟧) :
    q7 (k := k) n (p + q) = q7 n p + q7 n q := by
  simp [q7, TensorProduct.tmul_add, Finset.sum_add_distrib]

private theorem q9 (n j : ℕ) (hj : j < n) (p : A⟦X⟧) :
    coeff j (q2 (q7 (k := k) n p)) = coeff j p := by
  simp only [q7, map_sum, q3]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

private theorem qa (n : ℕ) (g : k⟦X⟧) (a : A) :
    q7 n (q2 (g ⊗ₜ[k] a)) = (↑(trunc n g) : k⟦X⟧) ⊗ₜ[k] a := by
  unfold q7
  rw [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [q3, ← TensorProduct.smul_tmul,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.smul_eq_C_mul]

private theorem qb (n : ℕ) (u : k⟦X⟧ ⊗[k] A) :
    u - q7 n (q2 u) ∈
      (q4 k ^ n • ⊤ : Submodule k⟦X⟧ (k⟦X⟧ ⊗[k] A)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp [q7]
  | tmul g a =>
    rw [qa, ← TensorProduct.sub_tmul, q5]
    refine ⟨PowerSeries.mk (fun j => coeff (j + n) g) ⊗ₜ[k] a, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← sub_eq_of_eq_add (eq_X_pow_mul_shift_add_trunc n g)]
  | add u v hu hv =>
    rw [map_add, q8, add_sub_add_comm]
    exact Submodule.add_mem _ hu hv

private theorem qc (n : ℕ) (u : k⟦X⟧ ⊗[k] A)
    (h : ∀ j < n, coeff j (q2 u) = 0) :
    u ∈ (q4 k ^ n • ⊤ : Submodule k⟦X⟧ (k⟦X⟧ ⊗[k] A)) := by
  have hz : q7 (k := k) n (q2 u) = 0 := by
    unfold q7
    exact Finset.sum_eq_zero fun j hj => by
      rw [h j (Finset.mem_range.mp hj), TensorProduct.tmul_zero]
  simpa only [hz, sub_zero] using qb n u

private theorem qd (n : ℕ) :
    Function.Injective
      ((q2 : k⟦X⟧ ⊗[k] A →ₗ[k⟦X⟧] A⟦X⟧).reduceModIdeal (q4 k ^ n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero, q6] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  exact qc n u hx

private theorem qe :
    Function.Bijective (AdicCompletion.map (q4 k)
      (q2 : k⟦X⟧ ⊗[k] A →ₗ[k⟦X⟧] A⟦X⟧)) := by
  constructor
  · intro x y h
    apply AdicCompletion.ext
    intro n
    apply qd (A := A) n
    exact congrArg (fun z : AdicCompletion (q4 k) A⟦X⟧ => z.val n) h
  · apply AdicCompletion.map_surjective_of_mkQ_comp_surjective
    intro x
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    use q7 1 p
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, ← pow_one (q4 k), q6]
    intro j hj
    simp [q9 1 j hj]

private theorem qf : IsAdicComplete (q4 k) A⟦X⟧ where
  haus' p hp := by
    apply PowerSeries.ext
    intro j
    simpa using (q6 (k := k) (j + 1) p).mp
      (SModEq.zero.mp (hp (j + 1))) j (Nat.lt_succ_self j)
  prec' f hf := by
    refine ⟨PowerSeries.mk (fun j => coeff j (f (j + 1))), fun n => ?_⟩
    rw [SModEq.sub_mem, q6]
    intro j hj
    have h := (q6 (k := k) (j + 1) _).mp
      (SModEq.sub_mem.mp (hf (Nat.succ_le_of_lt hj))) j (Nat.lt_succ_self j)
    simp only [map_sub, coeff_mk, sub_eq_zero] at h ⊢
    exact h.symm

private theorem exists_equiv :
    Nonempty (A⟦X⟧ ≃ₗ[k⟦X⟧] AdicCompletion (q4 k) (k⟦X⟧ ⊗[k] A)) := by
  have := qf (k := k) (A := A)
  let e := LinearEquiv.ofBijective _ (qe (k := k) (A := A))
  exact ⟨(AdicCompletion.ofLinearEquiv (q4 k) A⟦X⟧).trans
    (e.restrictScalars k⟦X⟧).symm⟩

end

end OMA.S_mo_396568

theorem OMA.solution : type_of% @OMA.S_mo_396568.main := by
  intro k A _ _ _ _ _
  exact OMA.S_mo_396568.exists_equiv
