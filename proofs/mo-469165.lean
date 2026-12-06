import OMAStatements.S_mo_469165

open OMA.S_mo_469165 Finset

private def M : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -1, -3, 3; 3, 1, -1, -3; -3, 3, 1, -1; -1, -3, 3, 1]

private def T : Finset (Fin 4 × Fin 4) := univ.filter fun p => 0 < M p.1 p.2

private theorem cut_bound (S U : Finset (Fin 4)) :
    |∑ i ∈ S, ∑ j ∈ U, M i j| ≤ 4 := by
  have h : ∀ S U : Finset (Fin 4), |∑ i ∈ S, ∑ j ∈ U, M i j| ≤ 4 := by decide +kernel
  exact h S U

theorem OMA.solution : type_of% @OMA.S_mo_469165.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f hf T'
    let R (i : Fin n) := univ.filter fun j => (i, j) ∈ T'
    have he : (∑ p ∈ T', f p.1 p.2) = ∑ i, ∑ j ∈ R i, f i j := by
      let g (p : Fin n × Fin n) := if p ∈ T' then f p.1 p.2 else 0
      calc
        (∑ p ∈ T', f p.1 p.2) = ∑ p, g p := by
          dsimp [g]
          rw [← sum_filter]
          simp
        _ = ∑ i, ∑ j ∈ R i, f i j := by
          rw [Fintype.sum_prod_type g]
          simp only [g, R, sum_filter]
    rw [he]
    calc
      (∑ i, ∑ j ∈ R i, f i j) ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        have h := (le_abs_self (rectangle f {i} (R i))).trans (hf.2 {i} (R i))
        simpa only [rectangle, sum_singleton] using h
      _ = n := by simp
  · let f (i j : Fin 4) : ℝ := (M i j : ℝ) / 4
    have hcast (S U : Finset (Fin 4)) :
        rectangle f S U = ((∑ i ∈ S, ∑ j ∈ U, M i j : ℤ) : ℝ) / 4 := by
      simp only [rectangle, f, Int.cast_sum, Finset.sum_div]
    refine ⟨f, T, ⟨?_, ?_⟩, ?_⟩
    · have h : (∑ i : Fin 4, ∑ j : Fin 4, M i j) = 0 := by decide
      rw [hcast, h]
      norm_num
    · intro S U
      have h : (|(∑ i ∈ S, ∑ j ∈ U, M i j : ℤ)| : ℤ) ≤ 4 := cut_bound S U
      have h' : |((∑ i ∈ S, ∑ j ∈ U, M i j : ℤ) : ℝ)| ≤ 4 := by exact_mod_cast h
      rw [hcast, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by simpa using h')
    · have h : (∑ p ∈ T, M p.1 p.2) = 16 := by decide
      have he : (∑ p ∈ T, f p.1 p.2) = ((∑ p ∈ T, M p.1 p.2 : ℤ) : ℝ) / 4 := by
        simp only [f, Int.cast_sum, Finset.sum_div]
      rw [he, h]
      norm_num
  · intro f hf
    have hbox (i j : Fin 4) (hij : i ≠ j) :
        f i i + f i j + (f j i + f j j) ≤ 1 := by
      have h := (le_abs_self (rectangle f {i, j} {i, j})).trans (hf.2 {i, j} {i, j})
      simpa [rectangle, sum_insert, hij] using h
    have h01 := hbox 0 1 (by decide)
    have h02 := hbox 0 2 (by decide)
    have h03 := hbox 0 3 (by decide)
    have h12 := hbox 1 2 (by decide)
    have h13 := hbox 1 3 (by decide)
    have h23 := hbox 2 3 (by decide)
    have htotal := hf.1
    simp [rectangle, Fin.sum_univ_four] at htotal
    simp [Fin.sum_univ_four]
    linarith
