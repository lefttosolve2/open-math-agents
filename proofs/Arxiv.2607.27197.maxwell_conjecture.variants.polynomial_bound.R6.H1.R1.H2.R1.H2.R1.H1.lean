import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1

/-! Combine all coefficients having the same two parameters. -/

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n c p b hb
  let param (j : Fin n) := (p j, b j)
  let pairs : Finset (ℝ × ℝ) := Finset.univ.image param
  let coeff (v : ℝ × ℝ) : ℝ := ∑ j ∈ Finset.univ.filter (fun j => param j = v), c j
  let enumerate : Fin pairs.card ≃ pairs :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe pairs)).symm
  refine ⟨pairs.card, fun j => coeff (enumerate j).val, fun j => (enumerate j).val.1,
    fun j => (enumerate j).val.2, ?_, ?_, ?_, ?_⟩
  · simpa [pairs] using (Finset.card_image_le (f := param) (s := Finset.univ))
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (enumerate j).property
    change 0 < (enumerate j).val.2
    rw [← hi]
    exact hb i
  · intro i j h
    exact enumerate.injective (Subtype.ext h)
  · intro s
    let kernel (v : ℝ × ℝ) : ℝ := (s - v.1) / (Real.sqrt ((s - v.1) ^ 2 + v.2)) ^ 3
    have hmaps (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) : param j ∈ pairs :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    simp only [mul_div_assoc]
    change (∑ j, c j * kernel (param j)) =
      ∑ j, coeff (enumerate j).val * kernel (enumerate j).val
    calc
      _ = ∑ v ∈ pairs, ∑ j ∈ Finset.univ.filter (fun j => param j = v),
          c j * kernel (param j) := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ v ∈ pairs, coeff v * kernel v := by
        apply Finset.sum_congr rfl
        intro v _
        simp only [coeff, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ v : pairs, coeff v.val * kernel v.val := by
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach pairs (fun v => coeff v * kernel v)).symm
      _ = _ := (enumerate.sum_comp (fun v : pairs => coeff v.val * kernel v.val)).symm
