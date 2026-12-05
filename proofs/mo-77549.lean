import OMAStatements.S_mo_77549

open OMA.S_mo_77549

theorem OMA.solution : type_of% @OMA.S_mo_77549.main := by
  intro n A hA b lam
  have hzero (i : Fin n) (hi : lam i = 0) : b i = 0 :=
    if_pos hi
  have hidentity (i : Fin n) (x : ℝ) :
      b i ^ 2 / lam i - (2 * b i * x - lam i * x ^ 2) =
        lam i * (x - b i / lam i) ^ 2 := by
    by_cases hi : lam i = 0
    · simp [hi, hzero i hi]
    · field_simp
      <;> ring
  constructor
  · intro h x
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    apply sub_nonneg.mp
    rw [hidentity]
    exact mul_nonneg (hA.eigenvalues_nonneg i) (sq_nonneg _)
  · intro h
    have hx := h (fun i => b i / lam i)
    convert hx using 1
    apply Finset.sum_congr rfl
    intro i _
    have hi := hidentity i (b i / lam i)
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at hi
    exact sub_eq_zero.mp hi
