import OMAStatements.S_mo_449320

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_449320.main := by
  let c : ℕ → ℝ := fun n => if Even n then 1 else 2
  let A : (n : ℕ) → Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ :=
    fun n => c n • (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ)
  let B : (n : ℕ) → Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ :=
    fun n => (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ)
  have hc_pos : ∀ n, 0 < c n := by
    intro n
    dsimp only [c]
    split_ifs <;> norm_num
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro n
    have h1_pos : (1 : Matrix (OMA.S_mo_449320.Cols n) (OMA.S_mo_449320.Cols n) ℝ).PosDef :=
      Matrix.PosDef.one
    have hA_pos : (A n).PosDef := h1_pos.smul (hc_pos n)
    refine ⟨hA_pos, h1_pos, fun i j hij => ?_⟩
    simp [A, B, Matrix.one_apply_ne hij]
  · intro n F hunit
    dsimp only [OMA.S_mo_449320.statistic, A, B]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    rfl
  · rintro ⟨l, hl⟩
    have h_even : Filter.Tendsto (fun k : ℕ => if Even (2 * k) then (1 : ℝ) else 2)
        Filter.atTop (nhds l) :=
      hl.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have h_odd : Filter.Tendsto (fun k : ℕ => if Even (2 * k + 1) then (1 : ℝ) else 2)
        Filter.atTop (nhds l) :=
      hl.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have he1 : (fun k : ℕ => if Even (2 * k) then (1 : ℝ) else 2) = fun _ => (1 : ℝ) := by
      ext k
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simp [hev]
    have ho2 : (fun k : ℕ => if Even (2 * k + 1) then (1 : ℝ) else 2) = fun _ => (2 : ℝ) := by
      ext k
      have hnot : ¬ Even (2 * k + 1) := by
        rintro ⟨m, hm⟩
        omega
      simp [hnot]
    rw [he1] at h_even
    rw [ho2] at h_odd
    have hl1 : l = 1 := tendsto_nhds_unique h_even tendsto_const_nhds
    have hl2 : l = 2 := tendsto_nhds_unique h_odd tendsto_const_nhds
    linarith
