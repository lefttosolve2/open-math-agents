import OMAStatements.S_mo_45330
import Mathlib

/-- The path `0 - 1 - 2 - 3`. -/
def OMA.P4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun i j => j.val = i.val + 1)

/-- Four unit vectors of `ℂ^3` whose orthogonality graph is the path. -/
noncomputable def OMA.vecs : Fin 4 → Fin 3 → ℂ :=
  ![![0, 3/5, 4/5], ![1, 0, 0], ![0, 1, 0], ![3/5, 0, 4/5]]

theorem OMA.vecs_rep : OMA.S_mo_45330.IsOrthRep OMA.P4 OMA.vecs := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [OMA.S_mo_45330.ip, OMA.vecs, Fin.sum_univ_three, map_ofNat] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_45330.ip, OMA.vecs, OMA.P4, SimpleGraph.fromRel_adj, Fin.sum_univ_three] at hij ⊢

/-- A `3 × 3` unitary matrix with zero diagonal is supported on one of the two `3`-cycles. -/
theorem OMA.zero_diag_type (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hd : ∀ k, M k k = 0) :
    (M 0 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0) ∨ (M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 1 = 0) := by
  have row (i j : Fin 3) := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hM) i) j
  have r00 := row 0 0
  have r11 := row 1 1
  have r22 := row 2 2
  have r01 := row 0 1
  have r02 := row 0 2
  have r12 := row 1 2
  have c12 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hM) 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, hd] at r00 r11 r22 r01 r02 r12 c12
  by_cases h : M 0 1 = 0
  · left
    have h02 : M 0 2 ≠ 0 := by
      intro h'
      simp [h, h'] at r00
    have h12 : M 1 2 = 0 := r01.resolve_left h02
    have h10 : M 1 0 ≠ 0 := by
      intro h'
      simp [h12, h'] at r11
    exact ⟨h, h12, r12.resolve_left h10⟩
  · right
    have h02 : M 0 2 = 0 := c12.resolve_left h
    have h21 : M 2 1 = 0 := r02.resolve_left h
    have h20 : M 2 0 ≠ 0 := by
      intro h'
      simp [h21, h'] at r22
    exact ⟨h02, r12.resolve_right h20, h21⟩

/-- Among three zero-diagonal `3 × 3` unitaries, one of `AB`, `BC`, `ABC` has zero diagonal. -/
theorem OMA.no_three (A B C : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hC : C ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (dA : ∀ k, A k k = 0) (dB : ∀ k, B k k = 0) (dC : ∀ k, C k k = 0) :
    (∀ k, (A * B) k k = 0) ∨ (∀ k, (B * C) k k = 0) ∨ (∀ k, (A * B * C) k k = 0) := by
  rcases OMA.zero_diag_type A hA dA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
  rcases OMA.zero_diag_type B hB dB with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
  rcases OMA.zero_diag_type C hC dC with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  all_goals first
    | (left; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]; done)
    | (right; left; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]; done)
    | (right; right; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_45330.main) := by
  intro h
  obtain ⟨U, hU⟩ := h 4 3 OMA.P4 ⟨OMA.vecs, OMA.vecs_rep⟩
  simp only [OMA.P4] at hU
  have h01 := (hU 0 1 (by decide)).mpr (by decide)
  have h12 := (hU 1 2 (by decide)).mpr (by decide)
  have h23 := (hU 2 3 (by decide)).mpr (by decide)
  have comp (i j k : Fin 4) :
      star (U i).1 * (U j).1 * (star (U j).1 * (U k).1) = star (U i).1 * (U k).1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U j).1,
      Matrix.mem_unitaryGroup_iff.mp (U j).2, Matrix.one_mul]
  have unitary (i j : Fin 4) : star (U i).1 * (U j).1 ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    ((U i)⁻¹ * U j).2
  rcases OMA.no_three _ _ _ (unitary 0 1) (unitary 1 2) (unitary 2 3) h01 h12 h23 with h | h | h
  · exact (hU 0 2 (by decide)).not.mpr (by decide) (by simpa only [comp] using h)
  · exact (hU 1 3 (by decide)).not.mpr (by decide) (by simpa only [comp] using h)
  · exact (hU 0 3 (by decide)).not.mpr (by decide) (by simpa only [comp] using h)
