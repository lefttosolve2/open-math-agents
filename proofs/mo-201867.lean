import OMAStatements.S_mo_201867

open Matrix OMA.S_mo_201867

private theorem abs_entry_le_one {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Orthogonal Q) (i j : Fin k) : |Q i j| ≤ 1 := by
  have hh := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j j) hQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hh
  have hh' : (Q i j)^2 ≤ 1 := calc
    (Q i j)^2 = Q i j * Q i j := pow_two _
    _ ≤ ∑ l, Q l j * Q l j :=
      Finset.single_le_sum (fun l _ => mul_self_nonneg (Q l j)) (Finset.mem_univ i)
    _ = 1 := hh
  nlinarith [sq_abs (Q i j), abs_nonneg (Q i j)]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  classical
  intro n k _ D
  let A := ∑ a, ∑ b, (D a b)^2
  let B := ∑ a, ∑ b, |D a b|
  let M := A + B + 1
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; linarith
  let S : Set (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :=
    {p | Toeplitz p.1 ∧ Orthogonal p.2}
  let C := ((Set.Icc (-M) M).matrix : Set (Matrix (Fin n) (Fin k) ℝ)).prod
    ((Set.Icc (-1 : ℝ) 1).matrix : Set (Matrix (Fin k) (Fin k) ℝ))
  have hS : IsClosed S := by
    change IsClosed ({p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
      Toeplitz p.1} ∩ {p | Orthogonal p.2})
    apply IsClosed.inter
    · simp only [Toeplitz, Set.ofPred_forall]
      repeat apply isClosed_iInter; intro
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · unfold Orthogonal
      exact isClosed_eq (by fun_prop) continuous_const
  have hC : IsCompact C := isCompact_Icc.matrix.prod isCompact_Icc.matrix
  have hCmem : (0, (1 : Matrix (Fin k) (Fin k) ℝ)) ∈ C := by
    refine ⟨fun _ _ => ⟨neg_nonpos.mpr hM, hM⟩, ?_⟩
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hzero : (0, (1 : Matrix (Fin k) (Fin k) ℝ)) ∈ C ∩ S :=
    ⟨hCmem, fun _ _ _ _ _ => rfl, by simp [Orthogonal]⟩
  let f := fun (p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) => loss D p.1 p.2
  have hf : Continuous f := by
    unfold f loss
    simp_rw [Matrix.mul_apply]
    fun_prop
  obtain ⟨⟨T, Q⟩, hmem, hmin⟩ := (hC.inter_right hS).exists_isMinOn ⟨_, hzero⟩ hf.continuousOn
  have hbase : loss D T Q ≤ A := by
    have h := hmin hzero
    simpa [f, loss, A] using h
  refine ⟨T, Q, hmem.2.1, hmem.2.2,
    fun i j => abs_le.mpr (hmem.1.1 i j),
    abs_entry_le_one hmem.2.2, ?_⟩
  intro U V hU hV
  by_cases hh : loss D U V ≤ A
  · have hb : ∀ i j, |U i j| ≤ M := by
      intro i j
      have hs : (U i j - (D * V) i j)^2 ≤ A := by
        apply le_trans _ hh
        apply le_trans (Finset.single_le_sum (fun b _ => sq_nonneg (U i b - (D * V) i b))
          (Finset.mem_univ j))
        exact Finset.single_le_sum
          (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (U a b - (D * V) a b))
          (Finset.mem_univ i)
      have hd : |(D * V) i j| ≤ B := by
        rw [Matrix.mul_apply]
        calc
          |∑ b, D i b * V b j| ≤ ∑ b, |D i b * V b j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b, |D i b| := by
            apply Finset.sum_le_sum
            intro b _
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_entry_le_one hV b j)
          _ ≤ B := Finset.single_le_sum
            (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (D a b)) (Finset.mem_univ i)
      have hdist : |U i j - (D * V) i j| ≤ A + 1 := by
        nlinarith [sq_abs (U i j - (D * V) i j),
          sq_nonneg (|U i j - (D * V) i j| - 1)]
      calc
        |U i j| = |(U i j - (D * V) i j) + (D * V) i j| := by rw [sub_add_cancel]
        _ ≤ |U i j - (D * V) i j| + |(D * V) i j| := abs_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    have hp : (U, V) ∈ C ∩ S := ⟨⟨fun i j => abs_le.mp (hb i j),
      fun i j => abs_le.mp (abs_entry_le_one hV i j)⟩, hU, hV⟩
    exact hmin hp
  · exact hbase.trans (le_of_not_ge hh)
