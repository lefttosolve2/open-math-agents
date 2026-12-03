import OMAStatements.S_arxiv_2210_14073

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  have hb₀ : 0 < b - 1 := sub_pos.mpr hb
  refine ⟨1 + 1 / (b - 1), by positivity, fun k => ?_⟩
  let N : ℕ := k + 1
  let f : ℝ → ℝ := fun x => x ^ (-b)
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hExp : -b < -1 := by linarith
  have hAnti : AntitoneOn f (Ici (N : ℝ)) :=
    fun x hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (hN.trans_le hx) hxy (by linarith)
  have hPos : ∀ x ∈ Ioi (N : ℝ), 0 ≤ f x :=
    fun x hx => Real.rpow_nonneg (hN.trans hx).le _
  have hSum : Summable fun j : ℕ => f (j : ℝ) := Real.summable_nat_rpow.mpr hExp
  have hShift : Summable fun j : ℕ => f ((j + N : ℕ) : ℝ) :=
    (summable_nat_add_iff N).mpr hSum
  have hInt : IntegrableOn f (Ioi (N : ℝ)) := integrableOn_Ioi_rpow_of_lt hExp hN
  have hEval : ∫ x in Ioi (N : ℝ), f x =
      (1 / (b - 1)) * (N : ℝ) ^ (1 - b) := by
    rw [show (∫ x in Ioi (N : ℝ), f x) = _ from integral_Ioi_rpow_of_lt hExp hN,
      show -b + 1 = 1 - b by ring]
    field_simp [show 1 - b ≠ 0 by linarith, hb₀.ne']
    ring
  have hTerm : f (N : ℝ) ≤ (N : ℝ) ^ (1 - b) := by
    exact Real.rpow_le_rpow_of_exponent_le (by simp [N]) (by linarith)
  have hUpper : (∑' j : ℕ, f ((j + N : ℕ) : ℝ)) ≤
      (1 + 1 / (b - 1)) * (N : ℝ) ^ (1 - b) := by
    rw [hShift.tsum_eq_zero_add]
    simp only [Nat.zero_add]
    have hLater := hAnti.tsum_comp_add_le_integral N hInt hPos
    rw [hEval] at hLater
    rw [add_mul, one_mul]
    exact add_le_add hTerm (by simpa only [Nat.add_right_comm] using hLater)
  have hLower := hAnti.integral_le_tsum_comp_add N hSum hPos
  rw [hEval] at hLower
  have hRewrite (j : ℕ) : f ((j + N : ℕ) : ℝ) =
      1 / (((j + k + 1 : ℕ) : ℝ) ^ b) := by
    rw [show j + N = j + k + 1 by simp [N, Nat.add_assoc]]
    exact (Real.rpow_neg (Nat.cast_nonneg _) b).trans (one_div _).symm
  simp_rw [hRewrite] at hLower hUpper
  simpa only [N, Nat.cast_add, Nat.cast_one] using And.intro hLower hUpper
