import OMAStatements.S_mo_267829
open Matrix OMA.S_mo_267829
open scoped Kronecker

namespace MixedTranspose

private def q0 (A : Qubit) (j : Fin 2) : Qubit :=
  if j = 0 then A else Aᵀ

private def mixed (A : Qubit) : TwoQubits :=
  blockDiagonal (q0 A)

private def q1 (B : Qubit) : TwoQubits := (1 : Qubit) ⊗ₖ B

private lemma q2 (A B : Qubit) : mixed (A + B) = mixed A + mixed B := by
  unfold mixed
  rw [← blockDiagonal_add]
  congr 1
  funext j
  by_cases h : j = 0 <;> simp [q0, h]

private lemma q3 (c : ℂ) (A : Qubit) : mixed (c • A) = c • mixed A := by
  unfold mixed
  rw [← blockDiagonal_smul]
  congr 1
  funext j
  by_cases h : j = 0 <;> simp [q0, h]

private def q4 : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubits :=
  LinearMap.mk₂ ℂ (fun A B => mixed A * q1 B)
    (by intro A B C; rw [q2, add_mul])
    (by intro c A B; rw [q3, smul_mul_assoc])
    (by intro A B C; simp only [q1, kronecker_add, mul_add])
    (by intro c A B; simp only [q1, kronecker_smul, mul_smul_comm])

private lemma q5 (A : Qubit) (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    mixed A ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  have hb (j : Fin 2) : q0 A j * (q0 A j)ᴴ = 1 := by
    have hu : q0 A j ∈ unitaryGroup (Fin 2) ℂ := by
      by_cases h : j = 0
      · simpa [q0, h] using hA
      · simpa [q0, h, transpose_mem_unitaryGroup_iff] using hA
    exact mem_unitaryGroup_iff.mp hu
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, mixed, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have he : (fun j => q0 A j * (q0 A j)ᴴ) = 1 := funext hb
  rw [he, blockDiagonal_one]

private lemma q6 (A : Qubit) (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    q1 A ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  have hA' : A * Aᴴ = 1 := mem_unitaryGroup_iff.mp hA
  apply mem_unitaryGroup_iff.mpr
  simp [q1, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, hA']

private lemma q7 (A B : Qubit) (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) : q4 A B ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
  mul_mem (q5 A hA) (q6 B hB)

private lemma q8 (A : Qubit) : q4 A 1 = mixed A := by
  change mixed A * ((1 : Qubit) ⊗ₖ (1 : Qubit)) = _
  rw [one_kronecker_one, mul_one]

private lemma q9 : onFirst 1 = 1 := one_kronecker_one

private lemma qa : mixed 1 = 1 := by
  have h : q0 1 = 1 := by
    funext j
    simp [q0]
  rw [mixed, h, blockDiagonal_one]

private lemma qb (A B : Qubit) : onFirst (A * B) = onFirst A * onFirst B := by
  simpa only [onFirst, mul_one] using mul_kronecker_mul A B (1 : Qubit) (1 : Qubit)

private def X : Qubit := fun i j => if i = j then 0 else 1

private def Z : Qubit := fun i j => if i = j then if i = 0 then 1 else -1 else 0

private lemma qc : Xᵀ = X := by
  ext i j
  simp [X, eq_comm]

private lemma qd : Zᵀ = Z := by
  ext i j
  by_cases h : i = j
  · subst j
    rfl
  · simp [Z, h, Ne.symm h]

private lemma qe : X ∈ unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_apply, X]

private lemma qf : Z ∈ unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Z]

private lemma qg : mixed (X * Z) ≠ mixed X * mixed Z := by
  intro h
  have he := congrArg (fun A : TwoQubits => A (0, 1) (1, 1)) h
  simp only [mixed, ← blockDiagonal_mul, blockDiagonal_apply] at he
  norm_num [q0, Matrix.mul_apply, Fin.sum_univ_two, X, Z] at he

private lemma qh : mixed (X * Z) ≠ mixed Z * mixed X := by
  intro h
  have he := congrArg (fun A : TwoQubits => A (0, 0) (1, 0)) h
  simp only [mixed, ← blockDiagonal_mul, blockDiagonal_apply] at he
  norm_num [q0, Matrix.mul_apply, Fin.sum_univ_two, X, Z] at he

private lemma qi :
    ¬ ∃ L R : TwoQubits,
      L ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧ R ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      ∀ U : Qubit, U ∈ unitaryGroup (Fin 2) ℂ →
        q4 U 1 = L * onFirst U * R ∨ q4 U 1 = L * onFirst Uᵀ * R := by
  rintro ⟨L, R, hL, _, h⟩
  simp only [q8] at h
  have hLR : L * R = 1 := by
    symm
    simpa only [transpose_one, q9, qa, mul_one, or_self] using
      h 1 (one_mem _)
  have hRL : R * L = 1 := by
    have hl := mem_unitaryGroup_iff'.mp hL
    calc
      R * L = (star L * (L * R)) * L := by rw [← mul_assoc (star L) L, hl, one_mul]
      _ = 1 := by rw [hLR, mul_one, hl]
  have hX : mixed X = L * onFirst X * R := by
    simpa only [qc, or_self] using h X qe
  have hZ : mixed Z = L * onFirst Z * R := by
    simpa only [qd, or_self] using h Z qf
  have hmul (A B : Qubit) :
      (L * onFirst A * R) * (L * onFirst B * R) = L * onFirst (A * B) * R := by
    calc
      _ = L * onFirst A * (R * L) * onFirst B * R := by simp only [mul_assoc]
      _ = _ := by rw [hRL, mul_one, qb, mul_assoc L]
  rcases h (X * Z) (mul_mem qe qf) with ha | ha
  · apply qg
    simpa only [hX, hZ, hmul] using ha
  · apply qh
    simpa only [transpose_mul, qc, qd, hX, hZ, hmul] using ha

end MixedTranspose

open MixedTranspose in
theorem OMA.solution : type_of% @OMA.S_mo_267829.main := by
  exact ⟨q4, q7, qi⟩
