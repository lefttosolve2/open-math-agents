import OMAStatements.S_mo_203065
open OMA.S_mo_203065
namespace OMAAux_S_mo_203065

theorem main_aux : ∃ R : G → M, R (false,false) = 1 ∧ (∀ g, IsUnit (R g)) ∧
  (∀ g h, ∃ c : ℂ, c ≠ 0 ∧ R g * R h = c • R (mul g h)) ∧
  ¬ ∃ s : G → ℂ, (∀ g, s g ≠ 0) ∧ ∀ g h, (s g • R g) * (s h • R h) = s (mul g h) • R (mul g h)  := by
  obtain ⟨X, hX⟩ : ∃ X : M, X = !![0,1;1,0] := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : M, Z = !![1,0;0,-1] := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : G → M, ∀ g, R g = (if g.1 then X else 1) * (if g.2 then Z else 1) := ⟨_, fun _ => rfl⟩
  have hXX : X * X = 1 := by
    rw [hX]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hZZ : Z * Z = 1 := by
    rw [hZ]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hZX : Z * X = -(X * Z) := by
    rw [hX, hZ]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hXu : IsUnit X := ⟨⟨X, X, hXX, hXX⟩, rfl⟩
  have hZu : IsUnit Z := ⟨⟨Z, Z, hZZ, hZZ⟩, rfl⟩
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rw [hR]; simp
  · intro g
    rw [hR]
    refine IsUnit.mul ?_ ?_
    · split_ifs
      exacts [hXu, isUnit_one]
    · split_ifs
      exacts [hZu, isUnit_one]
  · have hXZX : X * Z * X = -Z := by rw [mul_assoc, hZX, mul_neg, ← mul_assoc, hXX, one_mul]
    have hZXZ : Z * (X * Z) = -X := by rw [← mul_assoc, hZX, neg_mul, mul_assoc, hZZ, mul_one]
    have hXXZ : X * (X * Z) = Z := by rw [← mul_assoc, hXX, one_mul]
    have hXZZ : X * Z * Z = X := by rw [mul_assoc, hZZ, mul_one]
    have hXZXZ : X * Z * (X * Z) = -1 := by rw [mul_assoc, hZXZ, mul_neg, hXX]
    rintro ⟨a, b⟩ ⟨c, d⟩
    refine ⟨if b && c then -1 else 1, by split_ifs <;> norm_num, ?_⟩
    rw [hR, hR, hR]
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [mul, hXX, hZZ, hZX, hXZX, hZXZ, hXXZ, hXZZ, hXZXZ]
  · rintro ⟨s, hs, h⟩
    have h1 := h (true, false) (false, true)
    have h2 := h (false, true) (true, false)
    have e1 : mul (true, false) (false, true) = (true, true) := rfl
    have e2 : mul (false, true) (true, false) = (true, true) := rfl
    rw [e1] at h1
    rw [e2] at h2
    have h3 := h1.trans h2.symm
    simp only [hR, Bool.false_eq_true, if_true, if_false, mul_one, one_mul] at h3
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hZX, mul_comm (s (false, true))] at h3
    have h4 := congrArg (fun A : M => A 0 1) h3
    simp [hX, hZ, Matrix.mul_apply, Fin.sum_univ_two] at h4
    have h5 : s (true, false) * s (false, true) = 0 := by linear_combination (-(1:ℂ)/2) * h4
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact hs _ h6
    · exact hs _ h6
end OMAAux_S_mo_203065

theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by exact @OMAAux_S_mo_203065.main_aux
