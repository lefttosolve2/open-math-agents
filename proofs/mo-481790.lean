import OMAStatements.S_mo_481790

namespace OMA.P_mo_481790

open OMA.S_mo_481790
open scoped BigOperators Matrix

private lemma degree_pos (n : ℕ) (i : Fin n) : 0 < degree n i := by
  unfold degree
  split_ifs <;> norm_num

private lemma transition_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ transition n i j := by
  unfold transition
  split_ifs
  · exact inv_nonneg.mpr (le_of_lt (degree_pos n i))
  · exact le_rfl

private lemma transition_row_sum (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ∑ j : Fin n, transition n i j = 1 := by
  unfold transition degree
  by_cases h0 : i.val = 0
  · have hlast : ¬ (i.val + 1 = n) := by omega
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [h0]
    · intro j _ hj
      have hjv : j.val ≠ 1 := fun h => hj (Fin.ext h)
      exact if_neg (by omega)
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hlast : i.val + 1 = n
    · rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
      · simp only [h0, hlast, or_true, ↓reduceIte]
        rw [if_pos (Or.inr (by omega))]
        norm_num
      · intro j _ hj
        have hjv : j.val ≠ n - 2 := fun h => hj (Fin.ext h)
        exact if_neg (by omega)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · let j1 : Fin n := ⟨i.val - 1, by omega⟩
      let j2 : Fin n := ⟨i.val + 1, by omega⟩
      have hne : j1 ≠ j2 := by
        intro h
        have := congrArg Fin.val h
        simp only [j1, j2] at this
        omega
      have hsum : ∑ j : Fin n, (if i.val + 1 = j.val ∨ j.val + 1 = i.val
            then (if i.val = 0 ∨ i.val + 1 = n then (1 : ℝ) else 2)⁻¹ else 0) =
          ∑ j ∈ ({j1, j2} : Finset (Fin n)), (if i.val + 1 = j.val ∨ j.val + 1 = i.val
            then (if i.val = 0 ∨ i.val + 1 = n then (1 : ℝ) else 2)⁻¹ else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact if_neg (by
          rintro (h | h)
          · exact hj.2 (Fin.ext (by simp only [j2]; omega))
          · exact hj.1 (Fin.ext (by simp only [j1]; omega)))
      rw [hsum, Finset.sum_pair hne]
      have ha : i.val + 1 = j1.val ∨ j1.val + 1 = i.val := Or.inr (by simp only [j1]; omega)
      have hb : i.val + 1 = j2.val ∨ j2.val + 1 = i.val := Or.inl (by simp only [j2])
      rw [if_pos ha, if_pos hb]
      simp only [h0, hlast, or_self, ↓reduceIte]
      norm_num

private lemma transition_pow_nonneg (n : ℕ) (t : ℕ) (i j : Fin n) :
    0 ≤ ((transition n) ^ t) i j := by
  induction t generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (ih i m) (transition_nonneg n m j)

private lemma transition_pow_row_sum (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (i : Fin n) :
    ∑ j : Fin n, ((transition n) ^ t) i j = 1 := by
  induction t generalizing i with
  | zero =>
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, transition_row_sum n hn, mul_one]
    exact ih i

private lemma transition_pow_parity (n : ℕ) (t : ℕ) (i j : Fin n)
    (hpar : (i.val + t) % 2 ≠ j.val % 2) : ((transition n) ^ t) i j = 0 := by
  induction t generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with hij
    · subst hij; omega
    · rfl
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : (i.val + k) % 2 = m.val % 2
    · have ht0 : transition n m j = 0 := by
        unfold transition
        split_ifs with hadj
        · omega
        · rfl
      rw [ht0, mul_zero]
    · rw [ih i m hm, zero_mul]

private lemma stationary_parity_sum (n : ℕ) (hn : 2 ≤ n) (b : ℕ) (hb : b < 2) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val % 2 = b), stationary n j = 1 / 2 := by
  -- Sum of degrees over vertices of parity b equals n - 1
  have hdeg : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val % 2 = b), degree n j =
      ((n - 1 : ℕ) : ℝ) := by
    have hcount : ∀ m : ℕ, 2 ≤ m →
        ∑ j ∈ (Finset.range m).filter (fun j => j % 2 = b),
          (if j = 0 ∨ j + 1 = m then (1 : ℝ) else 2) = ((m - 1 : ℕ) : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        interval_cases b
        · simp [Finset.sum_filter, Finset.sum_range_succ]
        · simp [Finset.sum_filter, Finset.sum_range_succ]
      | succ k hk ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        -- Rewrite the old sum on range k
        have hsplit : ∑ x ∈ Finset.range k,
            (if x % 2 = b then if x = 0 ∨ x + 1 = k + 1 then (1 : ℝ) else 2 else 0) =
            (∑ x ∈ Finset.range k,
              (if x % 2 = b then if x = 0 ∨ x + 1 = k then (1 : ℝ) else 2 else 0)) +
            (if (k - 1) % 2 = b then (1 : ℝ) else 0) := by
          have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
          have hrest : ∑ x ∈ (Finset.range k).erase (k - 1),
              (if x % 2 = b then if x = 0 ∨ x + 1 = k + 1 then (1 : ℝ) else 2 else 0) =
              ∑ x ∈ (Finset.range k).erase (k - 1),
              (if x % 2 = b then if x = 0 ∨ x + 1 = k then (1 : ℝ) else 2 else 0) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxlt := Finset.mem_range.mp (Finset.mem_of_mem_erase hx)
            have hxne := Finset.ne_of_mem_erase hx
            have h1 : ¬ (x + 1 = k + 1) := by omega
            have h2 : ¬ (x + 1 = k) := by omega
            simp only [h1, h2, or_false]
          rw [hrest]
          have hk1_ne0 : ¬ (k - 1 = 0) := by omega
          have hk1_eq : k - 1 + 1 = k := by omega
          have hk1_ne : ¬ (k = k + 1) := by omega
          simp only [hk1_ne0, hk1_eq, hk1_ne, or_false, or_true, ↓reduceIte]
          split_ifs <;> ring
        by_cases hkb : k % 2 = b
        · rw [if_pos hkb, Finset.sum_insert (by simp)]
          rw [Finset.sum_filter, hsplit, ← Finset.sum_filter, ih]
          have hkb' : ¬ ((k - 1) % 2 = b) := by omega
          have hkor : k = 0 ∨ k + 1 = k + 1 := Or.inr rfl
          rw [if_pos hkor, if_neg hkb', add_zero]
          have : (k + 1 - 1 : ℕ) = (k - 1 : ℕ) + 1 := by omega
          rw [this]; push_cast; ring
        · rw [if_neg hkb, Finset.sum_filter, hsplit, ← Finset.sum_filter, ih]
          have hkb' : (k - 1) % 2 = b := by omega
          rw [if_pos hkb']
          have : (k + 1 - 1 : ℕ) = (k - 1 : ℕ) + 1 := by omega
          rw [this]; push_cast; ring
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val % 2 = b), degree n j =
        ∑ j ∈ (Finset.range n).filter (fun j => j % 2 = b),
          (if j = 0 ∨ j + 1 = n then (1 : ℝ) else 2) := by
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
        exact ⟨j.isLt, hj⟩
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩
      · intro j _; rfl
    rw [hbij]
    exact hcount n hn
  unfold stationary
  rw [← Finset.sum_div, hdeg]
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    exact_mod_cast Nat.ne_of_gt this
  field_simp [hne]

private lemma transition_le_half (n : ℕ) (m j : Fin n) (hm0 : m.val ≠ 0) (hmlast : m.val + 1 ≠ n) :
    transition n m j ≤ 1 / 2 := by
  have hd : degree n m = 2 := by
    unfold degree
    exact if_neg (by omega)
  unfold transition
  rw [hd]
  split_ifs <;> norm_num

private lemma transition_sq_le (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) :
    ((transition n) ^ 2) i j ≤ 3 / 4 := by
  rw [sq, Matrix.mul_apply]
  -- Every term P(i, m) * P(m, j) is bounded; sum over m ∈ {i-1, i+1}
  by_cases hi0 : i.val = 0
  · have hsum : ∑ m : Fin n, transition n i m * transition n m j =
        transition n i ⟨1, by omega⟩ * transition n ⟨1, by omega⟩ j := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · intro m _ hm
        have hmv : m.val ≠ 1 := fun h => hm (Fin.ext h)
        have h0 : transition n i m = 0 := by
          unfold transition
          exact if_neg (by omega)
        rw [h0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    have h1 : transition n i ⟨1, by omega⟩ = 1 := by
      unfold transition degree; simp [hi0]
    have h2 : transition n ⟨1, by omega⟩ j ≤ 1 / 2 :=
      transition_le_half n ⟨1, by omega⟩ j (by simp) (by simp; omega)
    rw [h1, one_mul]
    linarith
  · by_cases hilast : i.val + 1 = n
    · have hsum : ∑ m : Fin n, transition n i m * transition n m j =
          transition n i ⟨n - 2, by omega⟩ * transition n ⟨n - 2, by omega⟩ j := by
        rw [Finset.sum_eq_single ⟨n - 2, by omega⟩]
        · intro m _ hm
          have hmv : m.val ≠ n - 2 := fun h => hm (Fin.ext h)
          have h0 : transition n i m = 0 := by
            unfold transition; exact if_neg (by omega)
          rw [h0, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      have h1 : transition n i ⟨n - 2, by omega⟩ = 1 := by
        unfold transition degree
        have hadj : i.val + 1 = n - 2 ∨ n - 2 + 1 = i.val := Or.inr (by omega)
        rw [if_pos hadj, if_pos (Or.inr hilast)]
        norm_num
      have h2 : transition n ⟨n - 2, by omega⟩ j ≤ 1 / 2 :=
        transition_le_half n ⟨n - 2, by omega⟩ j (by simp; omega) (by simp; omega)
      rw [h1, one_mul]
      linarith
    · let m1 : Fin n := ⟨i.val - 1, by omega⟩
      let m2 : Fin n := ⟨i.val + 1, by omega⟩
      have hne : m1 ≠ m2 := fun h => by
        have := congrArg Fin.val h; simp only [m1, m2] at this; omega
      have hsum : ∑ m : Fin n, transition n i m * transition n m j =
          transition n i m1 * transition n m1 j + transition n i m2 * transition n m2 j := by
        rw [← Finset.sum_pair (f := fun m => transition n i m * transition n m j) hne]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have h0 : transition n i m = 0 := by
          unfold transition
          exact if_neg (by
            rintro (h | h)
            · exact hm.2 (Fin.ext (by simp only [m2]; omega))
            · exact hm.1 (Fin.ext (by simp only [m1]; omega)))
        rw [h0, zero_mul]
      rw [hsum]
      have hp1 : transition n i m1 = 1 / 2 := by
        unfold transition degree
        have ha : i.val + 1 = m1.val ∨ m1.val + 1 = i.val := Or.inr (by simp [m1]; omega)
        simp [hi0, hilast, ha]
      have hp2 : transition n i m2 = 1 / 2 := by
        unfold transition degree
        have ha : i.val + 1 = m2.val ∨ m2.val + 1 = i.val := Or.inl (by simp [m2])
        simp [hi0, hilast, ha]
      rw [hp1, hp2]
      have hm_le : ∀ m : Fin n, transition n m j ≤ 1 := by
        intro m
        unfold transition degree
        split_ifs <;> norm_num
      by_cases hm1_end : m1.val = 0
      · have hm2_int : transition n m2 j ≤ 1 / 2 :=
          transition_le_half n m2 j (by simp only [m2]; omega)
            (by simp only [m1, m2] at hm1_end ⊢; omega)
        linarith [hm_le m1]
      · have hm1_int : transition n m1 j ≤ 1 / 2 :=
          transition_le_half n m1 j hm1_end (by simp only [m1]; omega)
        linarith [hm_le m2]

theorem solution : type_of% @OMA.S_mo_481790.main := by
  refine ⟨?_, ?_⟩
  · intro n hn t
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val % 2 = t % 2)
    let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val % 2 = (1 - t % 2))
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; omega
    have hunion : S ∪ T = Finset.univ := by
      ext j
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← hunion, Finset.sum_union hdisj]
    have hS : (1 / 2 : ℝ) ≤ ∑ j ∈ S, |((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j| := by
      have h1 : ∑ j ∈ S, (((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j) ≤
          ∑ j ∈ S, |((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j| :=
        Finset.sum_le_sum fun j _ => le_abs_self _
      have hsumP : ∑ j ∈ S, ((transition n) ^ t) ⟨0, by omega⟩ j = 1 := by
        rw [← transition_pow_row_sum n hn t ⟨0, by omega⟩, ← hunion, Finset.sum_union hdisj]
        have hT0 : ∑ j ∈ T, ((transition n) ^ t) ⟨0, by omega⟩ j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact transition_pow_parity n t ⟨0, by omega⟩ j (by simp; omega)
        rw [hT0, add_zero]
      have hsumPi : ∑ j ∈ S, stationary n j = 1 / 2 :=
        stationary_parity_sum n hn (t % 2) (Nat.mod_lt t (by norm_num))
      rw [Finset.sum_sub_distrib, hsumP, hsumPi] at h1
      linarith
    have hT : (1 / 2 : ℝ) ≤ ∑ j ∈ T, |((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j| := by
      have hsumPi : ∑ j ∈ T, stationary n j = 1 / 2 :=
        stationary_parity_sum n hn (1 - t % 2) (by omega)
      have hEq : ∑ j ∈ T, |((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j| =
          ∑ j ∈ T, stationary n j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [transition_pow_parity n t ⟨0, by omega⟩ j (by simp; omega), zero_sub, abs_neg]
        apply abs_of_nonneg
        unfold stationary
        exact div_nonneg (le_of_lt (degree_pos n j)) (by positivity)
      rw [hEq, hsumPi]
    linarith
  · intro n hn μ ⟨hμ0, hμ1⟩
    set v : Fin n → ℝ := μ ᵥ* (transition n) ^ 2
    have hv0 : ∀ j, 0 ≤ v j := by
      intro j
      simp only [v, Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ0 i) (transition_pow_nonneg n 2 i j)
    have hv_sum : ∑ j : Fin n, v j = 1 := by
      simp only [v, Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, transition_pow_row_sum n (by omega) 2, mul_one]
      exact hμ1
    have hv_le : ∀ j, v j ≤ 3 / 4 := by
      intro j
      simp only [v, Matrix.vecMul, dotProduct]
      calc ∑ i : Fin n, μ i * ((transition n) ^ 2) i j
          ≤ ∑ i : Fin n, μ i * (3 / 4) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (transition_sq_le n (by omega) i j) (hμ0 i)
        _ = (∑ i : Fin n, μ i) * (3 / 4) := (Finset.sum_mul _ _ _).symm
        _ = 3 / 4 := by rw [hμ1, one_mul]
    have hπ0 : ∀ j, 0 ≤ stationary n j := fun j =>
      div_nonneg (le_of_lt (degree_pos n j)) (by positivity)
    have hπ_sum : ∑ j : Fin n, stationary n j = 1 := by
      let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val % 2 = 0)
      let T : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val % 2 = 1)
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      have hunion : S ∪ T = Finset.univ := by
        ext j; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [← hunion, Finset.sum_union hdisj,
        stationary_parity_sum n (by omega) 0 (by norm_num),
        stationary_parity_sum n (by omega) 1 (by norm_num)]
      norm_num
    have hπ_le : ∀ j, stationary n j ≤ 1 / 20 := by
      intro j
      unfold stationary degree
      have hnm : (20 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        have : 20 ≤ n - 1 := by omega
        exact_mod_cast this
      split_ifs
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
    have hsq_v : ∑ j : Fin n, v j ^ 2 ≤ 3 / 4 := by
      calc ∑ j : Fin n, v j ^ 2
          ≤ ∑ j : Fin n, (3 / 4) * v j :=
            Finset.sum_le_sum fun j _ => by nlinarith [hv0 j, hv_le j]
        _ = (3 / 4) * ∑ j : Fin n, v j := (Finset.mul_sum _ _ _).symm
        _ = 3 / 4 := by rw [hv_sum, mul_one]
    have hsq_π : ∑ j : Fin n, stationary n j ^ 2 ≤ 1 / 20 := by
      calc ∑ j : Fin n, stationary n j ^ 2
          ≤ ∑ j : Fin n, (1 / 20) * stationary n j :=
            Finset.sum_le_sum fun j _ => by nlinarith [hπ0 j, hπ_le j]
        _ = (1 / 20) * ∑ j : Fin n, stationary n j := (Finset.mul_sum _ _ _).symm
        _ = 1 / 20 := by rw [hπ_sum, mul_one]
    have hle : ∑ j : Fin n, (v j - stationary n j) ^ 2 ≤
        (∑ j : Fin n, v j ^ 2) + ∑ j : Fin n, stationary n j ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by nlinarith [hv0 j, hπ0 j]
    linarith

end OMA.P_mo_481790

theorem OMA.solution : type_of% @OMA.S_mo_481790.main :=
  OMA.P_mo_481790.solution
