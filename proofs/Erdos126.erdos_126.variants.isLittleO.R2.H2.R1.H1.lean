import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1.H1 := by
  intro m hm
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (4 * m)
      (show (1 : ℝ) < 2 by norm_num)).eventuallyLE
  refine ⟨(M + 3) ^ 2, ?_⟩
  intro n hn D hD hd
  let k := n.sqrt + 1
  have hs : M + 3 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hnk : n ≤ k ^ 2 := (Nat.lt_succ_sqrt' n).le
  have hg : k ^ (4 * m) ≤ 2 ^ k := by
    have h := hM k (by unfold k; omega)
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (4 * m)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k)] at h
    exact_mod_cast h
  let A := D.primeFactors.filter (fun p => p < k)
  let B := D.primeFactors.filter (fun p => ¬ p < k)
  have hc : A.card + B.card = D.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p => p < k)
  -- Small primes lie in [2,k), so their count times k is at most n.
  have ha : A.card ≤ k - 2 := by
    rw [← Nat.card_Ico 2 k]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpD, hpk⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ico.mpr ⟨(Nat.mem_primeFactors.mp hpD).1.two_le, hpk⟩
  have hk : k * A.card ≤ n := by
    have he : A.card + 2 ≤ k := by unfold k at *; omega
    have hl := Nat.mul_le_mul_left k he
    unfold k at hl ⊢
    nlinarith [Nat.sqrt_le' n]
  have hb : k ^ B.card ≤ D := by
    calc
      _ = ∏ _p ∈ B, k := by simp
      _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod' fun p hp =>
        le_of_not_gt (Finset.mem_filter.mp hp).2
      _ ≤ D := Nat.le_of_dvd hD (dvd_trans
        (Finset.prod_dvd_prod_of_subset B D.primeFactors (fun p => p) (Finset.filter_subset _ _)) D.prod_primeFactors_dvd)
  let t := n / (12 * m)
  have ht : 12 * m * t ≤ n := Nat.mul_div_le n _
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ ((k ^ 2) ^ (m * D.primeFactors.card)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hnk _) _
    _ = (k ^ (4 * m)) ^ A.card * (k ^ B.card) ^ (4 * m) := by
      rw [← hc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ (2 ^ k) ^ A.card * (8 ^ t) ^ (4 * m) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hg _) (Nat.pow_le_pow_left (hb.trans hd) _)
    _ = 2 ^ (k * A.card + 12 * m * t) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ (2 ^ n) ^ 2 := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      omega
