import OMAStatements.S_mo_511509

open Finset OMA.S_mo_511509

theorem OMA.solution : type_of% @OMA.S_mo_511509.main := by
  classical
  constructor
  · intro n P Q d
    let a := fun ij : Fin n × Fin n => d ij.1 ij.2
    let s := support d
    have sum_support (f : ℝ → ℝ) (hf : f 0 = 0) :
        (∑ i ∈ s, f (a i)) = ∑ i, f (a i) := by
      change (∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), f (a i)) = _
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : a i = 0 <;> simp [h, hf]
    have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) (fun i => |a i|)
    simp only [one_mul, one_pow, sum_const, nsmul_one, sq_abs] at h
    rw [sum_support abs (abs_zero), sum_support (fun z => z^2) (by norm_num)] at h
    exact h
  · intro n s t P Q
    let f : Fin n ↪ Fin n × Fin n := ⟨fun i => (i, i), fun _ _ h => congrArg Prod.fst h⟩
    have hsub : support (P - Q) ⊆ (s ∪ t).map f := by
      rintro ⟨i,j⟩ h
      have hd : P i j - Q i j ≠ 0 := (Finset.mem_filter.mp h).2
      by_cases hij : i = j
      · subst j
        apply Finset.mem_map.mpr
        refine ⟨i, Finset.mem_union.mpr ?_, rfl⟩
        by_contra! hnot
        exact hd (by simp [P, Q, hnot.1, hnot.2])
      · exact False.elim (hd (by simp [P, Q, Matrix.diagonal_apply_ne _ hij]))
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_union_le s t)
