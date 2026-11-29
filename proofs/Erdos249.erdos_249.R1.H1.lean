import OMAReductions.R_Erdos249_erdos_249_R1
-- Step Erdos249.erdos_249.R1.H1: hypothesis H1 of reduction Erdos249.erdos_249.R1
-- Credit: @ehsanmok

open scoped Nat

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1.H1 := by
  unfold OMA.R_Erdos249_erdos_249_R1.H1
  intro h
  set f : ℕ → ℝ := fun n => (φ n : ℝ) / (2 ^ n : ℝ) with hf
  have hnn : ∀ n, 0 ≤ f n := fun n => by positivity
  have hle : ∀ n, f n ≤ (n:ℝ) ^ 1 * (1/2:ℝ)^n := fun n => by
    simp only [hf, one_div, inv_pow, ← div_eq_mul_inv, pow_one]
    gcongr
    exact_mod_cast Nat.totient_le n
  have hsum : Summable f :=
    Summable.of_nonneg_of_le hnn hle
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2:ℝ)) (by norm_num))
  have key : ∀ M : ℕ, (2:ℝ)^M * (∑' n, f n) =
      ((∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n) : ℕ) : ℝ) + (2:ℝ)^M * ∑' i, f (i + (M+1)) := by
    intro M
    rw [← hsum.sum_add_tsum_nat_add (M+1), mul_add]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    simp only [hf]
    rw [pow_sub₀ _ (by norm_num) hn']
    field_simp
  have tpos : ∀ M : ℕ, 0 < (2:ℝ)^M * ∑' i, f (i + (M+1)) := by
    intro M
    apply mul_pos (by positivity)
    refine ((summable_nat_add_iff (M+1)).2 hsum).tsum_pos (fun i => hnn _) 0 ?_
    simp only [hf, zero_add]
    apply div_pos _ (by positivity)
    exact_mod_cast Nat.totient_pos.2 (by omega)
  have tle : ∀ M : ℕ, (2:ℝ)^M * ∑' i, f (i + (M+1)) ≤ M + 2 := by
    intro M
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1/2) (by norm_num)
    have h2 := hasSum_geometric_two
    have hg := (h1.mul_left ((1/2:ℝ)^(M+1))).add (h2.mul_left ((1/2:ℝ)^(M+1) * (M+1)))
    have hfs := ((summable_nat_add_iff (M+1)).2 hsum).hasSum
    have hb := hasSum_le (fun i => ?_) hfs hg
    · have e : (2:ℝ)^M * ((1/2:ℝ)^(M+1) * ((1/2) / (1 - 1/2)^2) + (1/2:ℝ)^(M+1) * (M+1) * 2)
          = M + 2 := by
        rw [pow_succ, one_div_pow]
        field_simp
        ring
      rw [← e]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    · simp only [hf]
      have e : (1/2:ℝ)^(M+1) * ((i:ℝ) * (1/2)^i) + (1/2:ℝ)^(M+1) * (M+1) * (1/2)^i
          = ((i + (M+1) : ℕ) : ℝ) / 2^(i + (M+1)) := by
        push_cast
        simp only [one_div, inv_pow, pow_add]
        field_simp
      rw [e]
      gcongr
      exact_mod_cast Nat.totient_le _
  rintro ⟨r, hr⟩
  have x0 : 0 ≤ ∑' n, f n := tsum_nonneg hnn
  have r0 : 0 ≤ r := by exact_mod_cast hr ▸ x0
  set p := r.num.toNat with hp
  set q := r.den with hq
  have hpq : (p:ℝ) = q * ∑' n, f n := by
    rw [← hr, Rat.cast_def, hp, hq]
    have : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 r0)
    rw [this]
    field_simp
  have qpos : (0:ℝ) < q := by exact_mod_cast r.den_pos
  obtain ⟨M, hM⟩ := h p q r.den_pos
  have k := key M
  have t1 := tpos M
  have t2 := tle M
  have c : (((p * 2 ^ M : ℕ) : ℝ) ≤ ((q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) : ℕ) : ℝ)) ∨
      (((q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) + q * (M + 2) : ℕ) : ℝ) < ((p * 2 ^ M : ℕ) : ℝ)) := by
    rcases hM with hM | hM
    · exact Or.inl (by exact_mod_cast hM)
    · exact Or.inr (by exact_mod_cast hM)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at c
  generalize ((∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n) : ℕ) : ℝ) = S at c k
  generalize (2:ℝ)^M * ∑' i, f (i + (M+1)) = T at k t1 t2
  have hP : (p:ℝ) * 2^M = q * S + q * T := by
    rw [hpq, mul_assoc, mul_comm (∑' n, f n), k]; ring
  rcases c with c | c
  · nlinarith [mul_pos qpos t1]
  · nlinarith [mul_le_mul_of_nonneg_left t2 qpos.le]
