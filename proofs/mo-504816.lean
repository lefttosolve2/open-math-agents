import OMAStatements.S_mo_504816

open Matrix
open OMA.S_mo_504816

namespace OMA.PureSpinorCounterexample

private theorem gamma_apply (v : V) :
    gamma v = ∑ k : Fin 6, v k • generator k := by
  simp [gamma]

private theorem gamma_basis (k : Fin 6) :
    gamma (Pi.single k (1 : ℝ)) = generator k := by
  rw [gamma_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private abbrev MatZ := Matrix (Fin 8) (Fin 8) ℤ
private def castMat : MatZ →+* Mat := (Int.castRingHom ℝ).mapMatrix

set_option maxRecDepth 10000 in
private theorem carZ (i j : Fin 6) :
    generatorZ i * generatorZ j + generatorZ j * generatorZ i =
      if (i.val + 3) % 6 = j.val then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem car (i j : Fin 6) :
    generator i * generator j + generator j * generator i =
      if (i.val + 3) % 6 = j.val then 1 else 0 := by
  have h := congrArg castMat (carZ i j)
  rw [map_add, map_mul, map_mul] at h
  change generator i * generator j + generator j * generator i = _ at h
  by_cases hz : (i.val + 3) % 6 = j.val <;> simpa [hz] using h

private theorem gamma_sq (v : V) :
    gamma v * gamma v = algebraMap ℝ Mat (Q v) := by
  have h1 : gamma v * gamma v = ∑ i : Fin 6, ∑ j : Fin 6,
      (v i * v j) • (generator i * generator j) := by
    simp only [gamma_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm (v _) (v _)]
  have h2 : gamma v * gamma v = ∑ i : Fin 6, ∑ j : Fin 6,
      (v i * v j) • (generator j * generator i) := by
    rw [h1, Finset.sum_comm]
    simp only [mul_comm (v _) (v _)]
  have h3 : gamma v * gamma v + gamma v * gamma v = ∑ i : Fin 6, ∑ j : Fin 6,
      (v i * v j) • (if (i.val + 3) % 6 = j.val then (1 : Mat) else 0) := by
    calc
      _ = (∑ i : Fin 6, ∑ j : Fin 6, (v i * v j) • (generator i * generator j)) +
          (∑ i : Fin 6, ∑ j : Fin 6, (v i * v j) • (generator j * generator i)) :=
        congrArg₂ (· + ·) h1 h2
      _ = _ := by simp only [← Finset.sum_add_distrib, ← smul_add, car]
  apply Matrix.ext
  intro i j
  have e := congrArg (fun A : Mat => A i j) h3
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero] at e
    norm_num [Matrix.one_apply] at e
    change (gamma v * gamma v) i i + (gamma v * gamma v) i i =
      v 0 * v 3 + (v 1 * v 4 + (v 2 * v 5 + (v 3 * v 0 + (v 4 * v 1 + v 5 * v 2)))) at e
    norm_num [Q, Matrix.algebraMap_matrix_apply, QuadraticMap.linMulLin_apply]
    linarith
  · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero] at e
    norm_num [Matrix.one_apply, hij] at e
    norm_num [Matrix.algebraMap_matrix_apply, hij]
    linarith

private def ρ : CliffordAlgebra Q →ₐ[ℝ] Mat :=
  CliffordAlgebra.lift Q ⟨gamma, gamma_sq⟩

private theorem ρ_ι (v : V) : ρ (CliffordAlgebra.ι Q v) = gamma v :=
  CliffordAlgebra.lift_ι_apply gamma gamma_sq v

private def wordZ (i : Fin 8) : MatZ :=
  generatorZ 0 ^ (i.val % 2) *
  generatorZ 1 ^ (i.val / 2 % 2) *
  generatorZ 2 ^ (i.val / 4 % 2)

private def vacuumZ : MatZ :=
  generatorZ 3 * generatorZ 0 * (generatorZ 4 * generatorZ 1) *
    (generatorZ 5 * generatorZ 2)

private def annihilateZ (i : Fin 8) : MatZ :=
  generatorZ 5 ^ (i.val / 4 % 2) *
  generatorZ 4 ^ (i.val / 2 % 2) *
  generatorZ 3 ^ (i.val % 2)

set_option maxRecDepth 10000 in
private theorem vacuum_eq : vacuumZ = Matrix.single (0 : Fin 8) 0 (1 : ℤ) := by decide

set_option maxRecDepth 10000 in
private theorem word_vacuum (i : Fin 8) :
    wordZ i * Matrix.single 0 0 1 = Matrix.single i 0 1 := by
  fin_cases i <;> decide

set_option maxRecDepth 10000 in
private theorem annihilate_entry (j k : Fin 8) :
    annihilateZ j 0 k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> decide

private theorem vacuum_word (i j : Fin 8) :
    wordZ i * vacuumZ * annihilateZ j = Matrix.single i j (1 : ℤ) := by
  rw [vacuum_eq, word_vacuum]
  apply Matrix.ext
  intro k l
  by_cases hki : k = i
  · subst k
    rw [Matrix.single_mul_apply_same, one_mul, annihilate_entry]
    simp [Matrix.single_apply]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hki]
    simp [Ne.symm hki]

private theorem cast_gen_mem (k : Fin 6) : castMat (generatorZ k) ∈ ρ.range := by
  refine ⟨CliffordAlgebra.ι Q (Pi.single k (1 : ℝ)), ?_⟩
  change ρ (CliffordAlgebra.ι Q (Pi.single k 1)) = generator k
  rw [ρ_ι, gamma_basis]

private theorem unit_mem (i j : Fin 8) : Matrix.single i j (1 : ℝ) ∈ ρ.range := by
  have hh : castMat (wordZ i * vacuumZ * annihilateZ j) ∈ ρ.range := by
    simp only [wordZ, vacuumZ, annihilateZ, map_mul, map_pow]
    repeat' first | apply mul_mem | apply pow_mem
    all_goals apply cast_gen_mem
  rw [vacuum_word] at hh
  have hcast : castMat (Matrix.single i j (1 : ℤ)) = Matrix.single i j (1 : ℝ) := by
    change (Matrix.single i j (1 : ℤ)).map (Int.castRingHom ℝ) = _
    rw [Matrix.map_single, map_one]
  rw [hcast] at hh
  exact hh

private theorem ρ_surj : Function.Surjective ρ := by
  intro A
  change A ∈ ρ.range
  rw [Matrix.matrix_eq_sum_single A]
  apply sum_mem
  intro i _
  apply sum_mem
  intro j _
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
    ρ.range.smul_mem (unit_mem i j) (A i j)

private def evenIndex (j : Fin 8) : Prop :=
  j.val = 0 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 6

private instance (j : Fin 8) : Decidable (evenIndex j) := by
  unfold evenIndex
  infer_instance

private noncomputable def A : Mat := diagonal fun i => if evenIndex i then (2 : ℝ) else 1 / 2
private noncomputable def B : Mat := diagonal fun i => if evenIndex i then (1 / 2 : ℝ) else 2

private theorem AB : A * B = 1 := by
  rw [A, B, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : evenIndex i <;> norm_num [h]

private theorem BA : B * A = 1 := by
  rw [A, B, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : evenIndex i <;> norm_num [h]

private noncomputable def witness : Matˣ :=
  ⟨A, B, AB, BA⟩

private theorem witness_det : Matrix.det (witness : Mat) = 1 := by
  change Matrix.det A = 1
  rw [A, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ, evenIndex, Fin.val_succ]

private theorem parityZ (k : Fin 6) (i j : Fin 8) :
    generatorZ k i j = 0 ∨ (evenIndex i ↔ ¬ evenIndex j) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private theorem flip_generators (k : Fin 6) : generator k * A = B * generator k := by
  apply Matrix.ext
  intro i j
  rw [A, B, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases parityZ k i j with hz | hp
  · have hw : generator k i j = 0 := by simp [generator, hz]
    rw [hw, zero_mul, mul_zero]
  · by_cases hj : evenIndex j
    · have hi : ¬ evenIndex i := fun h => hp.mp h hj
      simp [hi, hj, mul_comm]
    · have hi : evenIndex i := hp.mpr hj
      simp [hi, hj, mul_comm]

private theorem flip_gamma (v : V) : gamma v * A = B * gamma v := by
  simp only [gamma_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    flip_generators]

private theorem annihilator (s : Spinor) (v : V) :
    gamma v *ᵥ ((witness : Mat) *ᵥ s) = 0 ↔ gamma v *ᵥ s = 0 := by
  change gamma v *ᵥ (A *ᵥ s) = 0 ↔ gamma v *ᵥ s = 0
  rw [Matrix.mulVec_mulVec, flip_gamma, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (fun z : Spinor => A *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, AB, one_mul, Matrix.mulVec_zero] using h'
  · intro h
    rw [h, Matrix.mulVec_zero]

private theorem gamma_10 (v : V) : gamma v 1 0 = v 0 := by
  norm_num [gamma_apply, Matrix.sum_apply, Fin.sum_univ_succ, Matrix.smul_apply, generator,
    generatorZ, smul_eq_mul]

private theorem gamma_32 (v : V) : gamma v 3 2 = v 0 := by
  norm_num [gamma_apply, Matrix.sum_apply, Fin.sum_univ_succ, Matrix.smul_apply, generator,
    generatorZ, smul_eq_mul]

private theorem no_normalizer :
    ¬ ∃ v : V, gamma v = A * gamma (Pi.single 0 1) * B := by
  rintro ⟨v, hv⟩
  have ha := congrArg (fun M : Mat => M 1 0) hv
  have hb := congrArg (fun M : Mat => M 3 2) hv
  change gamma v 1 0 = (A * gamma (Pi.single 0 1) * B) 1 0 at ha
  change gamma v 3 2 = (A * gamma (Pi.single 0 1) * B) 3 2 at hb
  rw [gamma_10] at ha
  rw [gamma_32] at hb
  rw [A, B, Matrix.mul_diagonal, Matrix.diagonal_mul, gamma_10] at ha
  rw [A, B, Matrix.mul_diagonal, Matrix.diagonal_mul, gamma_32] at hb
  change v 0 = (1 / 2 : ℝ) * 1 * (1 / 2) at ha
  change v 0 = (2 : ℝ) * 1 * 2 at hb
  norm_num at ha hb
  linarith

private theorem not_fullSpin (x : (CliffordAlgebra Q)ˣ) (hx : fullSpin x) :
    ρ (x : CliffordAlgebra Q) ≠ (witness : Mat) := by
  intro h
  change ρ (x : CliffordAlgebra Q) = A at h
  have hinv : ρ (↑x⁻¹ : CliffordAlgebra Q) = B := by
    calc
      ρ (↑x⁻¹ : CliffordAlgebra Q) = ρ (↑x⁻¹ : CliffordAlgebra Q) * (A * B) := by rw [AB, mul_one]
      _ = B := by rw [← mul_assoc, ← h, ← map_mul, Units.inv_mul, map_one, one_mul]
  obtain ⟨v, hv⟩ := lipschitzGroup.involute_act_ι_mem_range_ι hx.1
    (Pi.single 0 1)
  rw [CliffordAlgebra.involute_eq_of_mem_even hx.2.1] at hv
  apply no_normalizer
  exact ⟨v, by simpa only [map_mul, ρ_ι, h, hinv] using congrArg ρ hv⟩

theorem main_proof : type_of% @OMA.S_mo_504816.main :=
  ⟨ρ, witness, ρ_surj, ρ_ι, witness_det, annihilator, not_fullSpin⟩

end OMA.PureSpinorCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_504816.main := OMA.PureSpinorCounterexample.main_proof
