import OMAStatements.S_oeis_a089677

open Polynomial OMA.S_oeis_a089677

private lemma coeff_mul_factorial (F G : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (F * G) * (n.factorial : ℚ) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
        (PowerSeries.coeff k F * k.factorial) *
        (PowerSeries.coeff (n - k) G * (n - k).factorial) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => PowerSeries.coeff k F * PowerSeries.coeff j G), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [← hch]
  ring

private lemma fubini_zero : fubini 0 = 1 := by
  simp [fubini, fubiniSeries, PowerSeries.coeff_zero_eq_constantCoeff,
    show (2 : PowerSeries ℚ) = 1 + 1 by norm_num]

private lemma two_sub_exp_mul_fubini : (2 - PowerSeries.exp ℚ) * fubiniSeries = 1 := by
  refine PowerSeries.mul_inv_cancel _ ?_
  intro h
  simp [show (2 : PowerSeries ℚ) = 1 + 1 by norm_num] at h

private lemma fubini_pos_rec (n : ℕ) (hn : 1 ≤ n) :
    fubini n = ∑ k ∈ Finset.range n, (n.choose k : ℚ) * fubini k := by
  have hcoeff := congr_arg (fun P => PowerSeries.coeff n P * (n.factorial : ℚ)) two_sub_exp_mul_fubini
  rw [PowerSeries.coeff_one, if_neg (by omega), zero_mul, coeff_mul_factorial] at hcoeff
  have hsplit : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
        (PowerSeries.coeff k (2 - PowerSeries.exp ℚ) * k.factorial) *
        (PowerSeries.coeff (n - k) fubiniSeries * (n - k).factorial) =
      (n.choose 0 : ℚ) * (PowerSeries.coeff 0 (2 - PowerSeries.exp ℚ) * (0 : ℕ).factorial) *
        (PowerSeries.coeff n fubiniSeries * n.factorial) +
      ∑ k ∈ Finset.Ico 1 (n + 1), (n.choose k : ℚ) *
        (PowerSeries.coeff k (2 - PowerSeries.exp ℚ) * k.factorial) *
        (PowerSeries.coeff (n - k) fubiniSeries * (n - k).factorial) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    simp
  rw [hsplit] at hcoeff
  have h0 : PowerSeries.coeff 0 (2 - PowerSeries.exp ℚ) * ((0 : ℕ).factorial : ℚ) = 1 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff, show (2 : PowerSeries ℚ) = 1 + 1 by norm_num]
  have hico : ∑ k ∈ Finset.Ico 1 (n + 1), (n.choose k : ℚ) *
        (PowerSeries.coeff k (2 - PowerSeries.exp ℚ) * k.factorial) *
        (PowerSeries.coeff (n - k) fubiniSeries * (n - k).factorial) =
      -∑ j ∈ Finset.range n, (n.choose j : ℚ) * fubini j := by
    have hneg : ∀ k ∈ Finset.Ico 1 (n + 1),
        (n.choose k : ℚ) * (PowerSeries.coeff k (2 - PowerSeries.exp ℚ) * k.factorial) *
          (PowerSeries.coeff (n - k) fubiniSeries * (n - k).factorial) =
        -((n.choose (n - k) : ℚ) * fubini (n - k)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      have hne : k ≠ 0 := by omega
      have hc : PowerSeries.coeff k (2 - PowerSeries.exp ℚ) * (k.factorial : ℚ) = -1 := by
        rw [map_sub, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat _ 2).symm,
          PowerSeries.coeff_C, if_neg hne, zero_sub, PowerSeries.coeff_exp]
        simp [inv_mul_cancel₀ (show (k.factorial : ℚ) ≠ 0 by positivity)]
      rw [hc, Nat.choose_symm hkn]
      simp [fubini]
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_Ico.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have := Finset.mem_Ico.mp hk₁
      have := Finset.mem_Ico.mp hk₂
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  rw [h0, hico] at hcoeff
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at hcoeff
  change fubini n + -∑ j ∈ Finset.range n, (n.choose j : ℚ) * fubini j = 0 at hcoeff
  linarith

private lemma fubini_ge_one (n : ℕ) : 1 ≤ fubini n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [fubini_zero]
    · rw [fubini_pos_rec n (Nat.pos_of_ne_zero hn)]
      have h0 : 1 ≤ (n.choose 0 : ℚ) * fubini 0 := by simp [fubini_zero]
      have hrest : 0 ≤ ∑ k ∈ Finset.Ico 1 n, (n.choose k : ℚ) * fubini k := by
        refine Finset.sum_nonneg fun k hk => ?_
        have := ih k (Finset.mem_Ico.mp hk).2
        positivity
      rw [Finset.sum_range_eq_add_Ico _ (Nat.pos_of_ne_zero hn)]
      linarith

private lemma sequence_nonneg (n : ℕ) : 0 ≤ sequence n := by
  unfold OMA.S_oeis_a089677.sequence
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fubini_zero]
  · have h1 := fubini_ge_one n
    have hneg : (-1 : ℚ) ^ n ≤ 1 := by
      rcases Nat.even_or_odd n with h | h
      · rw [h.neg_one_pow]
      · rw [h.neg_one_pow]; norm_num
    linarith

private lemma sequence_zero : sequence 0 = 0 := by
  simp [OMA.S_oeis_a089677.sequence, fubini_zero]

private lemma sequence_one : sequence 1 = 1 := by
  have hf1 : fubini 1 = 1 := by
    rw [fubini_pos_rec 1 le_rfl]
    simp [fubini_zero]
  simp [OMA.S_oeis_a089677.sequence, hf1]

private lemma exp_mul_fubini : PowerSeries.exp ℚ * fubiniSeries = 2 * fubiniSeries - 1 := by
  have h := two_sub_exp_mul_fubini
  linear_combination -h

private lemma sum_choose_sequence (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * sequence k = fubini n := by
  let E_neg : PowerSeries ℚ := PowerSeries.mk fun k => (-1 : ℚ) ^ k / (k.factorial : ℚ)
  have hE : PowerSeries.exp ℚ * E_neg = 1 := by
    ext m
    apply mul_right_cancel₀ (show (m.factorial : ℚ) ≠ 0 by positivity)
    rw [coeff_mul_factorial, PowerSeries.coeff_one]
    have hsum : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) *
        (PowerSeries.coeff k (PowerSeries.exp ℚ) * k.factorial) *
        (PowerSeries.coeff (m - k) E_neg * (m - k).factorial)) =
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * (1 : ℚ) ^ k * (-1 : ℚ) ^ (m - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_exp]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div,
        inv_mul_cancel₀ (show (k.factorial : ℚ) ≠ 0 by positivity),
        E_neg, PowerSeries.coeff_mk, div_mul_cancel₀ _ (show ((m - k).factorial : ℚ) ≠ 0 by positivity)]
      ring
    have hbin : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * (1 : ℚ) ^ k * (-1 : ℚ) ^ (m - k) =
        ((1 : ℚ) + (-1 : ℚ)) ^ m := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, hbin]
    split_ifs with hm
    · subst hm; simp
    · simp [zero_pow hm]
  let G_seq : PowerSeries ℚ := (2 : ℚ)⁻¹ • (fubiniSeries - E_neg)
  have hG : PowerSeries.exp ℚ * G_seq = fubiniSeries - 1 := by
    dsimp [G_seq]
    rw [mul_smul_comm, mul_sub, exp_mul_fubini, hE]
    ext m
    simp [two_mul]
    ring
  have hcoeff := congr_arg (fun P => PowerSeries.coeff n P * (n.factorial : ℚ)) hG
  rw [coeff_mul_factorial] at hcoeff
  have hLHS : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
      (PowerSeries.coeff k (PowerSeries.exp ℚ) * k.factorial) *
      (PowerSeries.coeff (n - k) G_seq * (n - k).factorial) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * sequence k := by
    have h1 : ∀ k ∈ Finset.range (n + 1), (n.choose k : ℚ) *
        (PowerSeries.coeff k (PowerSeries.exp ℚ) * k.factorial) *
        (PowerSeries.coeff (n - k) G_seq * (n - k).factorial) =
        (n.choose (n - k) : ℚ) * sequence (n - k) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [PowerSeries.coeff_exp]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div,
        inv_mul_cancel₀ (show (k.factorial : ℚ) ≠ 0 by positivity), mul_one, Nat.choose_symm hkn]
      congr 1
      simp only [G_seq, E_neg, PowerSeries.coeff_smul, smul_eq_mul, map_sub, PowerSeries.coeff_mk,
        OMA.S_oeis_a089677.sequence, fubini]
      rw [mul_assoc, sub_mul, div_mul_cancel₀ _ (show ((n - k).factorial : ℚ) ≠ 0 by positivity)]
      ring
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have := Finset.mem_range.mp hk₁
      have := Finset.mem_range.mp hk₂
      omega
    · intro j hj; exact ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩
    · intro _ _; rfl
  have hRHS : PowerSeries.coeff n (fubiniSeries - 1) * (n.factorial : ℚ) = fubini n := by
    rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), sub_zero]
    rfl
  rw [hLHS, hRHS] at hcoeff
  exact hcoeff

private lemma bernoulli_fubini_sum (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), ((m + 1).choose k : ℚ) *
      ((Polynomial.bernoulli (m + 1 - k)).eval 0) * fubini k =
      ((m + 1 : ℚ)) * fubini m := by
  let B_ser : PowerSeries ℚ := PowerSeries.mk fun k => ((Polynomial.bernoulli k).eval 0) / (k.factorial : ℚ)
  have hBE : (PowerSeries.exp ℚ - 1) * B_ser = PowerSeries.X := by
    ext n
    rcases n with _ | n
    · simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · apply mul_right_cancel₀ (show ((n + 1).factorial : ℚ) ≠ 0 by positivity)
      rw [coeff_mul_factorial]
      have hsum : ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℚ) *
          (PowerSeries.coeff k (PowerSeries.exp ℚ - 1) * k.factorial) *
          (PowerSeries.coeff (n + 1 - k) B_ser * (n + 1 - k).factorial) =
          ∑ k ∈ Finset.Ico 1 (n + 2), ((n + 1).choose (n + 1 - k) : ℚ) *
            ((Polynomial.bernoulli (n + 1 - k)).eval 0) := by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n + 1))]
        have h0 : ((n + 1).choose 0 : ℚ) *
            (PowerSeries.coeff 0 (PowerSeries.exp ℚ - 1) * (0 : ℕ).factorial) *
            (PowerSeries.coeff (n + 1 - 0) B_ser * (n + 1 - 0).factorial) = 0 := by
          simp [PowerSeries.coeff_zero_eq_constantCoeff]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
        have hc : PowerSeries.coeff k (PowerSeries.exp ℚ - 1) * (k.factorial : ℚ) = 1 := by
          rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), sub_zero, PowerSeries.coeff_exp]
          simp [inv_mul_cancel₀ (show (k.factorial : ℚ) ≠ 0 by positivity)]
        rw [hc, mul_one, Nat.choose_symm hkn]
        simp only [B_ser, PowerSeries.coeff_mk,
          div_mul_cancel₀ _ (show ((n + 1 - k).factorial : ℚ) ≠ 0 by positivity)]
      rw [hsum]
      have hbij : ∑ k ∈ Finset.Ico 1 (n + 2), ((n + 1).choose (n + 1 - k) : ℚ) *
          ((Polynomial.bernoulli (n + 1 - k)).eval 0) =
          ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℚ) * ((Polynomial.bernoulli j).eval 0) := by
        refine Finset.sum_bij (fun k _ => n + 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          have := Finset.mem_Ico.mp hk₁
          have := Finset.mem_Ico.mp hk₂
          omega
        · intro j hj; exact ⟨n + 1 - j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hj; omega,
            by have := Finset.mem_range.mp hj; omega⟩, by have := Finset.mem_range.mp hj; omega⟩
        · intro _ _; rfl
      rw [hbij]
      have hsb := congr_arg (Polynomial.eval (0 : ℚ)) (Polynomial.sum_bernoulli n)
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] at hsb
      rw [hsb, Polynomial.eval_monomial]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [PowerSeries.coeff_X]
      · simp [PowerSeries.coeff_X, hn0, zero_pow hn0]
  have hEF : (PowerSeries.exp ℚ - 1) * fubiniSeries = fubiniSeries - 1 := by
    rw [sub_mul, one_mul, exp_mul_fubini]
    ring
  have hmain : B_ser * (fubiniSeries - 1) = PowerSeries.X * fubiniSeries := by
    calc B_ser * (fubiniSeries - 1)
        = B_ser * ((PowerSeries.exp ℚ - 1) * fubiniSeries) := by rw [hEF]
      _ = ((PowerSeries.exp ℚ - 1) * B_ser) * fubiniSeries := by ring
      _ = PowerSeries.X * fubiniSeries := by rw [hBE]
  have hcoeff := congr_arg (fun P => PowerSeries.coeff (m + 1) P * ((m + 1).factorial : ℚ)) hmain
  rw [coeff_mul_factorial] at hcoeff
  have hRHS : PowerSeries.coeff (m + 1) (PowerSeries.X * fubiniSeries) * ((m + 1).factorial : ℚ) =
      ((m + 1 : ℚ)) * fubini m := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k j => PowerSeries.coeff k PowerSeries.X * PowerSeries.coeff j fubiniSeries),
      Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X, Nat.factorial_succ, fubini]; ring
    · intro k _ hk1; simp [PowerSeries.coeff_X, hk1]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hRHS] at hcoeff
  have hLHS : ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℚ) *
      (PowerSeries.coeff k B_ser * k.factorial) *
      (PowerSeries.coeff (m + 1 - k) (fubiniSeries - 1) * (m + 1 - k).factorial) =
      ∑ k ∈ Finset.Icc 1 (m + 1), ((m + 1).choose k : ℚ) *
        ((Polynomial.bernoulli (m + 1 - k)).eval 0) * fubini k := by
    rw [Finset.sum_range_succ]
    have hlast : ((m + 1).choose (m + 1) : ℚ) *
        (PowerSeries.coeff (m + 1) B_ser * (m + 1).factorial) *
        (PowerSeries.coeff 0 (fubiniSeries - 1) * (0 : ℕ).factorial) = 0 := by
      have hc0 : PowerSeries.coeff 0 (fubiniSeries - 1) = 0 := by
        have hf0 : PowerSeries.coeff 0 fubiniSeries = 1 := by simpa [fubini] using fubini_zero
        simp [map_sub, hf0, PowerSeries.coeff_one]
      simp [hc0]
    rw [Nat.sub_self, hlast, add_zero]
    have hbij : ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℚ) *
        (PowerSeries.coeff k B_ser * k.factorial) *
        (PowerSeries.coeff (m + 1 - k) (fubiniSeries - 1) * (m + 1 - k).factorial) =
        ∑ k ∈ Finset.Icc 1 (m + 1), ((m + 1).choose k : ℚ) *
          ((Polynomial.bernoulli (m + 1 - k)).eval 0) * fubini k := by
      refine Finset.sum_bij (fun k _ => m + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        have := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have := Finset.mem_range.mp hk₁
        have := Finset.mem_range.mp hk₂
        omega
      · intro j hj
        have := Finset.mem_Icc.mp hj
        exact ⟨m + 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hklt : k < m + 1 := Finset.mem_range.mp hk
        have hne : m + 1 - k ≠ 0 := by omega
        rw [Nat.choose_symm hklt.le]
        simp only [B_ser, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one, if_neg hne,
          sub_zero, fubini, div_mul_cancel₀ _ (show (k.factorial : ℚ) ≠ 0 by positivity)]
        rw [Nat.sub_sub_self hklt.le]
    exact hbij
  rw [hLHS] at hcoeff
  exact hcoeff

private noncomputable def L_seq (p : Polynomial ℚ) : ℚ :=
  p.sum fun j c => c * sequence j

private lemma L_seq_add (p q : Polynomial ℚ) : L_seq (p + q) = L_seq p + L_seq q :=
  Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma L_seq_smul (a : ℚ) (p : Polynomial ℚ) : L_seq (a • p) = a * L_seq p := by
  rw [L_seq, L_seq, Polynomial.sum_smul_index' _ _ _ (fun _ => zero_mul _)]
  change (∑ n ∈ p.support, a • p.coeff n * sequence n) = a * ∑ n ∈ p.support, p.coeff n * sequence n
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [smul_eq_mul, mul_assoc]

private lemma L_seq_C (a : ℚ) : L_seq (C a) = 0 := by
  simp [L_seq, Polynomial.sum_C_index, sequence_zero]

private lemma L_seq_X_pow (j : ℕ) : L_seq (X ^ j) = sequence j := by
  rw [L_seq, Polynomial.sum_def, Finset.sum_eq_single j]
  · simp [coeff_X_pow]
  · intro k _ hne; rw [coeff_X_pow, if_neg hne, zero_mul]
  · intro hj; exfalso; have := Polynomial.notMem_support_iff.mp hj; simp [coeff_X_pow] at this

private lemma L_seq_one_add_X_pow (k : ℕ) :
    L_seq ((1 + X) ^ k) = if k = 0 then 0 else fubini k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [if_pos rfl, pow_zero, ← C_1, L_seq_C]
  · rw [if_neg hk]
    have hbin : (1 + X) ^ k = ∑ j ∈ Finset.range (k + 1), C (k.choose j : ℚ) * X ^ j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    rw [hbin]
    have hsum : L_seq (∑ j ∈ Finset.range (k + 1), C (k.choose j : ℚ) * X ^ j) =
        ∑ j ∈ Finset.range (k + 1), L_seq (C (k.choose j : ℚ) * X ^ j) := by
      clear hk hbin
      induction Finset.range (k + 1) using Finset.induction_on with
      | empty => simp [L_seq]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, L_seq_add, ih]
    rw [hsum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        L_seq (C (k.choose j : ℚ) * X ^ j) = (k.choose j : ℚ) * sequence j := by
      intro j _
      rw [← smul_eq_C_mul, L_seq_smul, L_seq_X_pow]
    rw [Finset.sum_congr rfl hterm]
    exact sum_choose_sequence k (Nat.pos_of_ne_zero hk)

private lemma bernoulli_natDegree_le (n : ℕ) : (Polynomial.bernoulli n).natDegree ≤ n := by
  rw [Polynomial.bernoulli_def]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma bernoulli_coeff_self (n : ℕ) : (Polynomial.bernoulli n).coeff n = 1 := by
  rw [Polynomial.bernoulli_def, finsetSum_coeff, Finset.sum_eq_single n]
  · simp [coeff_monomial]
  · intro k _ hne; simp [coeff_monomial, hne]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

private lemma bernoulli_is_monic (n : ℕ) : (Polynomial.bernoulli n).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (bernoulli_natDegree_le n) (bernoulli_coeff_self n)

private lemma bernoulli_natDegree_eq (n : ℕ) : (Polynomial.bernoulli n).natDegree = n :=
  le_antisymm (bernoulli_natDegree_le n) (le_natDegree_of_ne_zero (by rw [bernoulli_coeff_self]; norm_num))

private lemma L_seq_row (i : ℕ) : L_seq (row i) = if i = 1 then 1 else 0 := by
  rcases i with _ | _ | m
  · simp only [row, zero_ne_one, if_false]
    rw [← C_1, L_seq_C]
  · have hrow1 : row 1 = X + (-1 : ℚ) • 1 := by
      rw [row, difference]
      simp only [Nat.cast_zero, zero_add, inv_one, C_1, one_mul, pow_zero]
      rw [Polynomial.bernoulli_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one, tsub_zero, tsub_self]
      have hB1 : _root_.bernoulli 1 = -1 / 2 := by norm_num [_root_.bernoulli_one]
      have hB0 : _root_.bernoulli 0 = 1 := _root_.bernoulli_zero
      have hm1 : (monomial 1 (1 : ℚ)) = X := by ext k; simp [coeff_monomial, coeff_X, eq_comm]
      rw [hB1, hB0, hm1]
      simp only [monomial_zero_left, add_comp, C_comp, X_comp, eval_add, eval_C, eval_X]
      ext k
      simp only [coeff_add, coeff_sub, coeff_C, coeff_X, coeff_smul, smul_eq_mul, coeff_one]
      rcases k with _ | _ | k <;> norm_num
    rw [if_pos rfl, hrow1, L_seq_add, L_seq_smul, ← C_1, L_seq_C, mul_zero, add_zero,
      ← pow_one X, L_seq_X_pow, sequence_one]
  · simp only [row, difference]
    have hmon (k : ℕ) (c : ℚ) : monomial k c = C c * X ^ k := by
      ext n; simp [coeff_monomial, coeff_C_mul, coeff_X_pow, eq_comm]
    have hcomp : (Polynomial.bernoulli (m + 2)).comp (1 + X) =
        ∑ k ∈ Finset.range (m + 3),
          C (((m + 2).choose k : ℚ) * (Polynomial.bernoulli (m + 2 - k)).eval 0) * (1 + X) ^ k := by
      rw [Polynomial.bernoulli_def, Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmon, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.bernoulli_eval_zero]; ring
    have hL_comp : L_seq ((Polynomial.bernoulli (m + 2)).comp (1 + X)) =
        (m + 2 : ℚ) * fubini (m + 1) := by
      rw [hcomp]
      have hsum : L_seq (∑ k ∈ Finset.range (m + 3),
          C (((m + 2).choose k : ℚ) * (Polynomial.bernoulli (m + 2 - k)).eval 0) * (1 + X) ^ k) =
          ∑ k ∈ Finset.range (m + 3),
            L_seq (C (((m + 2).choose k : ℚ) * (Polynomial.bernoulli (m + 2 - k)).eval 0) *
              (1 + X) ^ k) := by
        clear hcomp
        induction Finset.range (m + 3) using Finset.induction_on with
        | empty => simp [L_seq]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, L_seq_add, ih]
      rw [hsum]
      have hterm : ∀ k ∈ Finset.range (m + 3),
          L_seq (C (((m + 2).choose k : ℚ) * (Polynomial.bernoulli (m + 2 - k)).eval 0) *
            (1 + X) ^ k) =
          if k = 0 then 0 else ((m + 2).choose k : ℚ) *
            (Polynomial.bernoulli (m + 2 - k)).eval 0 * fubini k := by
        intro k _
        rw [← smul_eq_C_mul, L_seq_smul, L_seq_one_add_X_pow]
        split_ifs <;> simp [mul_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (m + 2))]
      simp only [if_true, zero_add]
      have hIco : Finset.Ico 1 (m + 3) = Finset.Icc 1 (m + 2) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      have hsum' : ∑ k ∈ Finset.Icc 1 (m + 2),
          (if k = 0 then (0 : ℚ) else ((m + 2).choose k : ℚ) *
            (Polynomial.bernoulli (m + 2 - k)).eval 0 * fubini k) =
          ∑ k ∈ Finset.Icc 1 (m + 2), ((m + 2).choose k : ℚ) *
            (Polynomial.bernoulli (m + 2 - k)).eval 0 * fubini k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_neg (by have := (Finset.mem_Icc.mp hk).1; omega)]
      rw [hsum']
      have hbf := bernoulli_fubini_sum (m + 1)
      push_cast at hbf ⊢
      linarith
    rw [if_neg (by omega), sub_eq_add_neg, ← neg_one_smul ℚ ((1 + X) ^ (m + 1)), L_seq_add,
      L_seq_smul, ← smul_eq_C_mul, L_seq_smul]
    have hsub : L_seq ((Polynomial.bernoulli (m + 1 + 1)).comp (1 + X) -
        C ((Polynomial.bernoulli (m + 1 + 1)).eval 1)) =
        L_seq ((Polynomial.bernoulli (m + 1 + 1)).comp (1 + X)) := by
      rw [sub_eq_add_neg, L_seq_add, ← C_neg, L_seq_C, add_zero]
    rw [hsub, show m + 1 + 1 = m + 2 by omega, hL_comp, L_seq_one_add_X_pow, if_neg (by omega)]
    push_cast
    have hne : ((m : ℚ) + 2) ≠ 0 := by positivity
    field_simp [hne]; ring

private lemma row_natDegree_le (i : ℕ) : (row i).natDegree ≤ i := by
  rcases i with _ | m
  · simp [row]
  · simp only [row, difference]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · rw [natDegree_comp, bernoulli_natDegree_eq (m + 1),
          show (1 + X : Polynomial ℚ) = X + C 1 by rw [add_comm, C_1], natDegree_X_add_C, mul_one]
      · rw [natDegree_C]; exact Nat.zero_le _
    · rw [natDegree_pow, show (1 + X : Polynomial ℚ) = X + C 1 by rw [add_comm, C_1],
        natDegree_X_add_C, mul_one]; omega

private lemma row_diag_ne_zero (i : ℕ) : (row i).coeff i ≠ 0 := by
  rcases i with _ | m
  · simp [row]
  · simp only [row, difference]
    have hdeg : ((1 + X : Polynomial ℚ) ^ m).natDegree < m + 1 := by
      rw [natDegree_pow, show (1 + X : Polynomial ℚ) = X + C 1 by rw [add_comm, C_1],
        natDegree_X_add_C, mul_one]; omega
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hdeg, sub_zero, coeff_C_mul, coeff_sub,
      coeff_C, if_neg (Nat.succ_ne_zero m), sub_zero]
    have hcomp_coeff : ((Polynomial.bernoulli (m + 1)).comp (1 + X)).coeff (m + 1) = 1 := by
      have hm : (Polynomial.bernoulli (m + 1)).Monic := bernoulli_is_monic (m + 1)
      have h1X : (1 + X : Polynomial ℚ).Monic := by
        rw [add_comm, ← C_1]; exact monic_X_add_C 1
      have hdeg1X : (1 + X : Polynomial ℚ).natDegree = 1 := by
        rw [add_comm, ← C_1]; exact natDegree_X_add_C 1
      have hcomp_monic : ((Polynomial.bernoulli (m + 1)).comp (1 + X)).Monic :=
        hm.comp h1X (by rw [hdeg1X]; omega)
      have hcomp_deg : ((Polynomial.bernoulli (m + 1)).comp (1 + X)).natDegree = m + 1 := by
        rw [natDegree_comp, bernoulli_natDegree_eq, hdeg1X, mul_one]
      simpa [Polynomial.leadingCoeff, hcomp_deg] using hcomp_monic.leadingCoeff
    rw [hcomp_coeff, mul_one]
    positivity

theorem OMA.solution : type_of% @OMA.S_oeis_a089677.main := by
  intro N i
  let M := coefficientMatrix N
  have htri : M.transpose.BlockTriangular id := fun a b hab =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (row_natDegree_le b.val) hab)
  have hdet : M.det ≠ 0 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
    intro j _; exact row_diag_ne_zero j.val
  let v : Fin (N + 2) → ℚ := fun j => sequence j.val
  have hMv : Matrix.mulVec M v = Pi.single (1 : Fin (N + 2)) (1 : ℚ) := by
    ext r
    change (∑ j : Fin (N + 2), (row r.val).coeff j.val * sequence j.val) = _
    have hL : (∑ j : Fin (N + 2), (row r.val).coeff j.val * sequence j.val) = L_seq (row r.val) := by
      have hdeg : (row r.val).natDegree < N + 2 := lt_of_le_of_lt (row_natDegree_le r.val) r.isLt
      have hsupp : (row r.val).support ⊆ Finset.range (N + 2) := fun j hj =>
        Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj) hdeg)
      have hsum_range : L_seq (row r.val) =
          ∑ j ∈ Finset.range (N + 2), (row r.val).coeff j * sequence j := by
        rw [L_seq]
        exact Finset.sum_subset hsupp fun j _ hj => by simp [Polynomial.notMem_support_iff.mp hj]
      rw [hsum_range]
      refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr j.isLt)
        (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩,
          Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hL, L_seq_row]
    by_cases hr : r = 1
    · subst hr; simp
    · have hrval : r.val ≠ 1 := fun h => hr (Fin.ext h)
      simp [hrval, hr]
  have hv_eq : v = Matrix.mulVec M⁻¹ (Pi.single (1 : Fin (N + 2)) (1 : ℚ)) := by
    rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (Ne.isUnit hdet), Matrix.one_mulVec]
  have hcol : (M⁻¹) i 1 = v i := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using (congr_fun hv_eq i).symm
  rw [hcol, abs_of_nonneg (sequence_nonneg i.val)]
