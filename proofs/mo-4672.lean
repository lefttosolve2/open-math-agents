import OMAStatements.S_mo_4672

open OMA.S_mo_4672


theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hp
  by_cases ha : a < 0
  · have hempty : {x : ℝ | |p.eval x| = a} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      exact ⟨fun h => by linarith [abs_nonneg (p.eval x)], False.elim⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _
  · have ha0 : 0 ≤ a := le_of_not_gt ha
    by_cases ha_zero : a = 0
    · subst a
      have hpC : p ≠ Polynomial.C (0 : ℝ) := by
        intro h
        rw [h, Polynomial.natDegree_C] at hp
        exact Nat.lt_irrefl 0 hp
      have hset : {x : ℝ | |p.eval x| = 0} = (fun x => p.eval x) ⁻¹' {0} := by
        ext x
        simp [abs_eq_zero]
      rw [hset, Polynomial.preimage_eval_singleton hpC]
      calc
        ((p - Polynomial.C (0 : ℝ)).rootSet ℝ).ncard ≤ (p - Polynomial.C (0 : ℝ)).natDegree :=
          Polynomial.ncard_rootSet_le (p - Polynomial.C (0 : ℝ)) ℝ
        _ = p.natDegree := Polynomial.natDegree_sub_C
        _ ≤ 2 * p.natDegree := by nlinarith [hp]
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
      have hset : {x : ℝ | |p.eval x| = a} =
          {x : ℝ | p.eval x = a} ∪ {x : ℝ | p.eval x = -a} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        exact abs_eq ha0
      have hpCa : p ≠ Polynomial.C a := by
        intro h
        rw [h, Polynomial.natDegree_C] at hp
        exact Nat.lt_irrefl 0 hp
      have hpCna : p ≠ Polynomial.C (-a) := by
        intro h
        rw [h, Polynomial.natDegree_C] at hp
        exact Nat.lt_irrefl 0 hp
      have hA : Set.ncard {x : ℝ | p.eval x = a} ≤ p.natDegree := by
        have hsetA : {x : ℝ | p.eval x = a} = (fun x => p.eval x) ⁻¹' {a} := by
          ext x
          simp
        rw [hsetA, Polynomial.preimage_eval_singleton hpCa]
        calc
          ((p - Polynomial.C a).rootSet ℝ).ncard ≤ (p - Polynomial.C a).natDegree :=
            Polynomial.ncard_rootSet_le (p - Polynomial.C a) ℝ
          _ = p.natDegree := Polynomial.natDegree_sub_C
      have hB : Set.ncard {x : ℝ | p.eval x = -a} ≤ p.natDegree := by
        have hsetB : {x : ℝ | p.eval x = -a} = (fun x => p.eval x) ⁻¹' {-a} := by
          ext x
          simp
        rw [hsetB, Polynomial.preimage_eval_singleton hpCna]
        calc
          ((p - Polynomial.C (-a)).rootSet ℝ).ncard ≤ (p - Polynomial.C (-a)).natDegree :=
            Polynomial.ncard_rootSet_le (p - Polynomial.C (-a)) ℝ
          _ = p.natDegree := Polynomial.natDegree_sub_C
      rw [hset]
      calc
        Set.ncard ({x : ℝ | p.eval x = a} ∪ {x : ℝ | p.eval x = -a})
            ≤ Set.ncard {x : ℝ | p.eval x = a} + Set.ncard {x : ℝ | p.eval x = -a} :=
              Set.ncard_union_le _ _
        _ ≤ p.natDegree + p.natDegree := add_le_add hA hB
        _ = 2 * p.natDegree := by ring
