import OMAReductions.R_mo_295705_R1

-- Step mo-295705.R1.H1: hypothesis H1 of reduction mo-295705.R1
-- Credit: @jacob20071124
-- H1 := (1 / 4 : ℝ) ∈ {c : ℝ | 0 < c ∧ Admissible c}

private lemma real_ineq {k m S : ℝ} (hk : 0 < k) (hm0 : 0 ≤ m) (hm : m ≤ k * k / 2)
    (hsq : 0 ≤ k ^ 4 * m - k ^ 3 * S + k ^ 2 * m ^ 2) :
    S ≤ (1 - 1 / 4) * (k + k) * m := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have h1 : k * S ≤ k ^ 2 * m + m ^ 2 := by nlinarith
  have h2 : m ^ 2 ≤ k ^ 2 * m / 2 := by nlinarith
  have h3 : k * S ≤ 3 / 2 * k ^ 2 * m := by linarith
  have h4 : S ≤ 3 / 2 * k * m := by nlinarith
  linarith

theorem OMA.solution : OMA.R_mo_295705_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  intro V₁ V₂ _ _ _ _ E hcard hdens
  rcases Nat.eq_zero_or_pos (Fintype.card V₁) with h0 | hpos
  · have hempty : IsEmpty V₁ := Fintype.card_eq_zero_iff.mp h0
    have hE : E = ∅ := by
      ext ⟨a, _⟩
      exact (hempty.false a).elim
    simp [hE]
  · let k : ℝ := (Fintype.card V₁ : ℝ)
    have hk : 0 < k := Nat.cast_pos.mpr hpos
    have hk2 : (Fintype.card V₂ : ℝ) = k := by
      dsimp [k]
      exact_mod_cast hcard.symm
    let m : ℝ := (E.card : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hm : m ≤ k * k / 2 := by
      simpa [k, m, hk2] using hdens
    let d₁ : V₁ → ℝ := fun i => ((E.filter fun f => f.1 = i).card : ℝ)
    let d₂ : V₂ → ℝ := fun j => ((E.filter fun f => f.2 = j).card : ℝ)
    let A : V₁ → V₂ → ℝ := fun i j => if (i, j) ∈ E then 1 else 0
    let S₁ : ℝ := ∑ i : V₁, d₁ i ^ 2
    let S₂ : ℝ := ∑ j : V₂, d₂ j ^ 2
    have hA_row (i : V₁) : ∑ j : V₂, A i j = d₁ i := by
      simp only [A, Finset.sum_boole, d₁]
      congr 1
      refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj, trivial⟩
      · intro j₁ _ j₂ _ h
        exact (Prod.ext_iff.mp h).2
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter] at hab
        rcases hab with ⟨hab, rfl⟩
        exact ⟨b, by simp [hab], rfl⟩
    have hA_col (j : V₂) : ∑ i : V₁, A i j = d₂ j := by
      simp only [A, Finset.sum_boole, d₂]
      congr 1
      refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi, trivial⟩
      · intro i₁ _ i₂ _ h
        exact (Prod.ext_iff.mp h).1
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter] at hab
        rcases hab with ⟨hab, rfl⟩
        exact ⟨a, by simp [hab], rfl⟩
    have hA_sum : ∑ i : V₁, ∑ j : V₂, A i j = m := by
      rw [← Fintype.sum_prod_type (fun p : V₁ × V₂ => A p.1 p.2)]
      change ∑ p : V₁ × V₂, (if p ∈ E then (1 : ℝ) else 0) = m
      rw [Finset.sum_ite_mem]
      simp [m]
    have hsum_d₁ : ∑ i : V₁, d₁ i = m := by
      calc ∑ i : V₁, d₁ i = ∑ i : V₁, ∑ j : V₂, A i j :=
            Finset.sum_congr rfl fun i _ => (hA_row i).symm
        _ = m := hA_sum
    have hsum_d₂ : ∑ j : V₂, d₂ j = m := by
      calc ∑ j : V₂, d₂ j = ∑ j : V₂, ∑ i : V₁, A i j :=
            Finset.sum_congr rfl fun j _ => (hA_col j).symm
        _ = ∑ i : V₁, ∑ j : V₂, A i j := Finset.sum_comm
        _ = m := hA_sum
    have hA_sq (i : V₁) (j : V₂) : A i j ^ 2 = A i j := by
      simp only [A]
      split_ifs <;> norm_num
    have hAd₁ : ∑ i : V₁, ∑ j : V₂, A i j * d₁ i = S₁ := by
      calc ∑ i : V₁, ∑ j : V₂, A i j * d₁ i
          = ∑ i : V₁, (∑ j : V₂, A i j) * d₁ i := by simp_rw [Finset.sum_mul]
        _ = ∑ i : V₁, d₁ i ^ 2 := by simp_rw [hA_row, sq]
    have hAd₂ : ∑ i : V₁, ∑ j : V₂, A i j * d₂ j = S₂ := by
      rw [Finset.sum_comm]
      calc ∑ j : V₂, ∑ i : V₁, A i j * d₂ j
          = ∑ j : V₂, (∑ i : V₁, A i j) * d₂ j := by simp_rw [Finset.sum_mul]
        _ = ∑ j : V₂, d₂ j ^ 2 := by simp_rw [hA_col, sq]
    have hd₁_edge : ∑ e ∈ E, d₁ e.1 = S₁ := by
      calc ∑ e ∈ E, d₁ e.1
          = ∑ e ∈ Finset.univ ∩ E, d₁ e.1 := by rw [Finset.univ_inter]
        _ = ∑ p : V₁ × V₂, (if p ∈ E then d₁ p.1 else 0) :=
            (Finset.sum_ite_mem Finset.univ E (fun p : V₁ × V₂ => d₁ p.1)).symm
        _ = ∑ p : V₁ × V₂, A p.1 p.2 * d₁ p.1 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [A]
            split_ifs <;> ring
        _ = ∑ i : V₁, ∑ j : V₂, A i j * d₁ i :=
            Fintype.sum_prod_type (fun p : V₁ × V₂ => A p.1 p.2 * d₁ p.1)
        _ = S₁ := hAd₁
    have hd₂_edge : ∑ e ∈ E, d₂ e.2 = S₂ := by
      calc ∑ e ∈ E, d₂ e.2
          = ∑ e ∈ Finset.univ ∩ E, d₂ e.2 := by rw [Finset.univ_inter]
        _ = ∑ p : V₁ × V₂, (if p ∈ E then d₂ p.2 else 0) :=
            (Finset.sum_ite_mem Finset.univ E (fun p : V₁ × V₂ => d₂ p.2)).symm
        _ = ∑ p : V₁ × V₂, A p.1 p.2 * d₂ p.2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [A]
            split_ifs <;> ring
        _ = ∑ i : V₁, ∑ j : V₂, A i j * d₂ j :=
            Fintype.sum_prod_type (fun p : V₁ × V₂ => A p.1 p.2 * d₂ p.2)
        _ = S₂ := hAd₂
    have hLHS :
        (∑ e ∈ E, (((E.filter fun f => f.1 = e.1).card +
            (E.filter fun f => f.2 = e.2).card : ℕ) : ℝ)) = S₁ + S₂ := by
      push_cast
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hd₁_edge hd₂_edge
    have hsq :
        0 ≤ ∑ i : V₁, ∑ j : V₂, (k ^ 2 * A i j - k * d₁ i - k * d₂ j + m) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp (i : V₁) (j : V₂) :
        (k ^ 2 * A i j - k * d₁ i - k * d₂ j + m) ^ 2 =
          k ^ 4 * A i j - 2 * k ^ 3 * (A i j * d₁ i) - 2 * k ^ 3 * (A i j * d₂ j) +
          2 * k ^ 2 * m * A i j + k ^ 2 * d₁ i ^ 2 + k ^ 2 * d₂ j ^ 2 +
          2 * k ^ 2 * (d₁ i * d₂ j) - 2 * k * m * d₁ i - 2 * k * m * d₂ j + m ^ 2 := by
      have hAij := hA_sq i j
      linear_combination k ^ 4 * hAij
    have h1 : ∑ i : V₁, ∑ j : V₂, k ^ 4 * A i j = k ^ 4 * m := by
      simp_rw [← Finset.mul_sum, hA_sum]
    have h2 : ∑ i : V₁, ∑ j : V₂, 2 * k ^ 3 * (A i j * d₁ i) = 2 * k ^ 3 * S₁ := by
      simp_rw [← Finset.mul_sum, hAd₁]
    have h3 : ∑ i : V₁, ∑ j : V₂, 2 * k ^ 3 * (A i j * d₂ j) = 2 * k ^ 3 * S₂ := by
      simp_rw [← Finset.mul_sum, hAd₂]
    have h4 : ∑ i : V₁, ∑ j : V₂, 2 * k ^ 2 * m * A i j = 2 * k ^ 2 * m * m := by
      simp_rw [← Finset.mul_sum, hA_sum]
    have h5 : ∑ i : V₁, ∑ j : V₂, k ^ 2 * d₁ i ^ 2 = k ^ 3 * S₁ := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk2]
      calc ∑ i : V₁, k * (k ^ 2 * d₁ i ^ 2)
          = ∑ i : V₁, k ^ 3 * d₁ i ^ 2 := by refine Finset.sum_congr rfl fun i _ => by ring
        _ = k ^ 3 * S₁ := by rw [← Finset.mul_sum]
    have h6 : ∑ i : V₁, ∑ j : V₂, k ^ 2 * d₂ j ^ 2 = k ^ 3 * S₂ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc ∑ j : V₂, (Fintype.card V₁ : ℝ) * (k ^ 2 * d₂ j ^ 2)
          = ∑ j : V₂, k ^ 3 * d₂ j ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [k]; ring
        _ = k ^ 3 * S₂ := by rw [← Finset.mul_sum]
    have h7 : ∑ i : V₁, ∑ j : V₂, 2 * k ^ 2 * (d₁ i * d₂ j) = 2 * k ^ 2 * m ^ 2 := by
      calc ∑ i : V₁, ∑ j : V₂, 2 * k ^ 2 * (d₁ i * d₂ j)
          = 2 * k ^ 2 * ∑ i : V₁, (d₁ i * ∑ j : V₂, d₂ j) := by
            simp_rw [← Finset.mul_sum]
        _ = 2 * k ^ 2 * (∑ i : V₁, d₁ i * m) := by simp_rw [hsum_d₂]
        _ = 2 * k ^ 2 * ((∑ i : V₁, d₁ i) * m) := by rw [Finset.sum_mul]
        _ = 2 * k ^ 2 * m ^ 2 := by rw [hsum_d₁]; ring
    have h8 : ∑ i : V₁, ∑ j : V₂, 2 * k * m * d₁ i = 2 * k ^ 2 * m ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk2]
      calc ∑ i : V₁, k * (2 * k * m * d₁ i)
          = (2 * k ^ 2 * m) * ∑ i : V₁, d₁ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 2 * k ^ 2 * m ^ 2 := by rw [hsum_d₁]; ring
    have h9 : ∑ i : V₁, ∑ j : V₂, 2 * k * m * d₂ j = 2 * k ^ 2 * m ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc ∑ j : V₂, (Fintype.card V₁ : ℝ) * (2 * k * m * d₂ j)
          = (2 * k ^ 2 * m) * ∑ j : V₂, d₂ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [k]; ring
        _ = 2 * k ^ 2 * m ^ 2 := by rw [hsum_d₂]; ring
    have h10 : ∑ _i : V₁, ∑ _j : V₂, m ^ 2 = k ^ 2 * m ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk2]
      dsimp [k]; ring
    have hsum_exp :
        ∑ i : V₁, ∑ j : V₂, (k ^ 2 * A i j - k * d₁ i - k * d₂ j + m) ^ 2 =
          k ^ 4 * m - k ^ 3 * (S₁ + S₂) + k ^ 2 * m ^ 2 := by
      simp_rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      ring
    have hbound1 : 0 ≤ k ^ 4 * m - k ^ 3 * (S₁ + S₂) + k ^ 2 * m ^ 2 := by
      rw [← hsum_exp]
      exact hsq
    rw [hLHS, hk2]
    exact real_ineq hk hm0 hm hbound1
