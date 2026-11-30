import OMAStatements.S_mo_112289

namespace OMA.P112289

open Matrix

def A1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def A2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 1, 0]

theorem diag_of {n : ℕ} (A P D : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P.det) (hD : D.IsDiag)
    (h : A * P = P * D) : ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P.det ∧ (P⁻¹ * A * P).IsDiag := by
  refine ⟨P, hP, ?_⟩
  rw [mul_assoc, h, ← mul_assoc, nonsing_inv_mul _ hP, one_mul]
  exact hD

theorem A1_diag : ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧ (P⁻¹ * A1 * P).IsDiag := by
  refine diag_of A1 !![1, 1; Complex.I, -Complex.I] (diagonal ![Complex.I, -Complex.I]) ?_
    (isDiag_diagonal _) ?_
  · rw [det_fin_two_of, isUnit_iff_ne_zero]
    intro h
    have := congrArg Complex.im h
    simp at this
    norm_num at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A1, mul_apply, Fin.sum_univ_two]

theorem A2_diag : ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧ (P⁻¹ * A2 * P).IsDiag := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-3 : ℂ)
  have hω : ((1 + z) / 2) ^ 2 - (1 + z) / 2 + 1 = 0 := by linear_combination (-1 / 4 : ℂ) * hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  refine diag_of A2 !![1, 1; 1 - (1 + z) / 2, (1 + z) / 2]
    (diagonal ![(1 + z) / 2, 1 - (1 + z) / 2]) ?_ (isDiag_diagonal _) ?_
  · rw [det_fin_two_of, isUnit_iff_ne_zero]
    intro h
    apply hz0
    linear_combination h
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A2, mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination (-1 : ℂ) * hω | linear_combination hω | ring

theorem A1_sq : A1 ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, pow_succ, mul_apply, Fin.sum_univ_two]

theorem A2_cube : A2 ^ 3 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, pow_succ, mul_apply, Fin.sum_univ_two]

theorem negone_diag : ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧ (P⁻¹ * (-1) * P).IsDiag := by
  refine ⟨1, by simp, ?_⟩
  simp only [inv_one, one_mul, mul_one]
  exact isDiag_one.neg

def Form (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)

theorem perm_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ
  decide

theorem form_of (M : Matrix (Fin 2) (Fin 2) ℂ) (h : ∃ (d : Fin 2 → ℂ) (σ : Equiv.Perm (Fin 2)),
    M = diagonal d * σ.permMatrix ℂ) : Form M := by
  obtain ⟨d, σ, rfl⟩ := h
  rcases perm_cases σ with rfl | rfl
  · left
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, mul_apply, Fin.sum_univ_two]
  · right
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, mul_apply, Fin.sum_univ_two,
      Equiv.swap_apply_def]

theorem form_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) (hX : Form X) (hY : Form Y) : Form (X * Y) := by
  rcases hX with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hY with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left; simp [mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  · right; simp [mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  · right; simp [mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  · left; simp [mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]

theorem form_sq (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Form X) :
    (X * X) 0 1 = 0 ∧ (X * X) 1 0 = 0 := by
  rcases form_mul X X hX hX with h | ⟨h1, h2⟩
  · exact h
  · rcases hX with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp [mul_apply, Fin.sum_univ_two, h3, h4]
    · simp [mul_apply, Fin.sum_univ_two, h3, h4]

theorem diag_comm (U V : Matrix (Fin 2) (Fin 2) ℂ) (hU : U 0 1 = 0 ∧ U 1 0 = 0)
    (hV : V 0 1 = 0 ∧ V 1 0 = 0) : U * V = V * U := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, hU.1, hU.2, hV.1, hV.2] <;>
    ring

theorem conj_mul (C X Y : Matrix (Fin 2) (Fin 2) ℂ) (hC : IsUnit C.det) :
    (C⁻¹ * X * C) * (C⁻¹ * Y * C) = C⁻¹ * (X * Y) * C := by
  simp only [mul_assoc]
  rw [← mul_assoc C, mul_nonsing_inv _ hC, one_mul]

theorem conj_inj (C X Y : Matrix (Fin 2) (Fin 2) ℂ) (hC : IsUnit C.det)
    (h : C⁻¹ * X * C = C⁻¹ * Y * C) : X = Y := by
  have e : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, C * (C⁻¹ * Z * C) * C⁻¹ = Z := by
    intro Z
    simp only [← mul_assoc, mul_nonsing_inv _ hC, one_mul]
    rw [mul_assoc, mul_nonsing_inv _ hC, mul_one]
  rw [← e X, ← e Y, h]

theorem not_comm : A2 * A2 * (A1 * A2 * (A1 * A2)) ≠ A1 * A2 * (A1 * A2) * (A2 * A2) := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [A1, A2, mul_apply, Fin.sum_univ_two] at this

theorem contra (C : Matrix (Fin 2) (Fin 2) ℂ) (hC : IsUnit C.det)
    (h1 : ∃ (d : Fin 2 → ℂ) (σ : Equiv.Perm (Fin 2)), C⁻¹ * A1 * C = diagonal d * σ.permMatrix ℂ)
    (h2 : ∃ (d : Fin 2 → ℂ) (σ : Equiv.Perm (Fin 2)), C⁻¹ * A2 * C = diagonal d * σ.permMatrix ℂ) :
    False := by
  have f1 := form_of _ h1
  have f2 := form_of _ h2
  have hcomm := diag_comm _ _ (form_sq _ f2) (form_sq _ (form_mul _ _ f1 f2))
  simp only [conj_mul C _ _ hC] at hcomm
  exact not_comm (conj_inj C _ _ hC hcomm)

theorem pow_eq (i : Fin 2) : (![A1, A2] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i ^
    (![2, 3] : Fin 2 → ℕ) i = -1 := by
  fin_cases i
  · exact A1_sq
  · exact A2_cube

end OMA.P112289

open OMA.P112289 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112289.main) := by
  intro h
  obtain ⟨C, hC, hM⟩ := h 2 (Fin 2) ![A1, A2]
    (fun i => by
      fin_cases i
      · exact A1_diag
      · exact A2_diag)
    ⟨![2, 3], fun i => by fin_cases i <;> decide,
      fun i => by rw [pow_eq i]; exact negone_diag,
      fun i j => by rw [pow_eq i, pow_eq j]⟩
  exact contra C hC (hM 0) (hM 1)
