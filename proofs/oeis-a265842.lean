import OMAStatements.S_oeis_a265842

/-!
# Proof of OEIS A265842

We prove Kotesovec's conjecture for OEIS A265842:
`Real.log (a n : ℝ) ~ 5 * Real.sqrt ((n : ℝ) / 2) * (Real.log (2 * (n : ℝ)) - 2)` as `n → ∞`.

The proof is an elementary squeeze:
1. Lower bound: choose `m` with `m * (m - 1) / 2 < n ≤ m * (m + 1) / 2` and `r := m * (m + 1) / 2 - n`,
   then `S := (Finset.Icc 1 m).erase r` sums to `n` and satisfies `∏ k ∈ S, k ≥ (m - 1)!`, giving
   `Real.log (a n : ℝ) ≥ 5 * Real.log ((m - 1)! : ℝ)`.
2. Upper bound: each subset `S ⊆ {1..n}` summing to `n` has cardinality `k ≤ √(2n)`, and
   log-AM-GM gives `∏ x ∈ S, x ^ 5 ≤ exp (5 * √(n / 2) * log (2n))`. Meanwhile the number of
   such subsets is at most `exp (2 * √n)` via the generating function at `exp (-1 / √n)`.
3. Dividing both bounds by `5 * √(n / 2) * (log (2n) - 2)` squeezes the ratio to `1`.
-/

namespace OMA.S_oeis_a265842

private lemma sum_Icc_one (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) / 2 := by
  have h2 : 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  omega

private lemma prod_Icc_one (m : ℕ) : ∏ k ∈ Finset.Icc 1 m, k = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma log_factorial_ge (M : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 ≤ Real.log (M.factorial : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hm1pos.ne' hfac.ne']
    have hlog : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
    rw [Real.log_div hm1pos.ne' hmpos.ne'] at hlog
    have hmul : (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog hmpos.le
      have hsimp : (m : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1) = 1 := by
        push_cast
        field_simp [hmpos.ne']
        ring
      linarith
    push_cast at hmul ⊢
    linarith

private lemma mul_log_sub_mono {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u * (Real.log u - 1) ≤ v * (Real.log v - 1) := by
  have hupos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hvpos : 0 < v := lt_of_lt_of_le hupos huv
  have hlog_u : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hu
  have hlog_uv : Real.log u ≤ Real.log v := Real.log_le_log hupos huv
  have h1 : 0 ≤ (v - u) * (Real.log v - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ u * (Real.log v - Real.log u) :=
    mul_nonneg hupos.le (by linarith)
  linarith

private lemma lower_bound_a (n : ℕ) (hn : 20 ≤ n) :
    1 ≤ a n ∧
    5 * ((Real.sqrt (2 * (n : ℝ)) - 2) * (Real.log (Real.sqrt (2 * (n : ℝ)) - 2) - 1)) ≤
      Real.log (a n : ℝ) := by
  set t := Nat.sqrt (2 * n)
  set m := if n ≤ t * (t + 1) / 2 then t else t + 1
  have ht_le : t * t ≤ 2 * n := Nat.sqrt_le (2 * n)
  have ht_gt : 2 * n < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (2 * n)
  have ht_ge : 6 ≤ t := by
    by_contra h
    push Not at h
    have : t * t ≤ 25 := by nlinarith
    have : (t + 1) * (t + 1) ≤ 36 := by nlinarith
    omega
  have hm_ge : 6 ≤ m := by
    dsimp [m]
    split_ifs <;> omega
  have hm_le_n : m ≤ n := by
    have ht_lt : t < n := by nlinarith
    dsimp [m]
    split_ifs <;> omega
  have hm_hi : n ≤ m * (m + 1) / 2 := by
    dsimp [m]
    split_ifs with h
    · exact h
    · have h2 : 2 ∣ (t + 1) * (t + 2) := by
        have := (Nat.even_mul_succ_self (t + 1)).two_dvd
        simpa [add_assoc] using this
      have hdiv : 2 * ((t + 1) * (t + 1 + 1) / 2) = (t + 1) * (t + 2) := by
        simpa [add_assoc] using Nat.mul_div_cancel' h2
      nlinarith
  have hm_lo : m * (m - 1) / 2 < n := by
    dsimp [m]
    split_ifs with h
    · have h2 : 2 ∣ t * (t - 1) := by
        have := (Nat.even_mul_succ_self (t - 1)).two_dvd
        have heq : (t - 1) * (t - 1 + 1) = t * (t - 1) := by
          rw [Nat.sub_add_cancel (by omega), mul_comm]
        rwa [← heq]
      have : t * (t - 1) < t * t := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    · have heq : (t + 1) * (t + 1 - 1) = t * (t + 1) := by
        rw [Nat.add_sub_cancel, mul_comm]
      rw [heq]
      omega
  set r := m * (m + 1) / 2 - n
  have hr_lt : r < m := by
    have h2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    have h2' : 2 ∣ m * (m - 1) := by
      have := (Nat.even_mul_succ_self (m - 1)).two_dvd
      have heq : (m - 1) * (m - 1 + 1) = m * (m - 1) := by
        rw [Nat.sub_add_cancel (by omega), mul_comm]
      rwa [← heq]
    have hdiv1 : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2
    have hdiv2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' h2'
    have hdiff : m * (m + 1) = m * (m - 1) + 2 * m := by
      zify [show 1 ≤ m by omega]
      ring
    omega
  set S : Finset ℕ := (Finset.Icc 1 m).erase r
  have hS_sub : S ⊆ Finset.Icc 1 n := by
    intro x hx
    have hx' := Finset.mem_of_mem_erase hx
    rw [Finset.mem_Icc] at hx' ⊢
    omega
  have hS_sum : ∑ k ∈ S, k = n := by
    by_cases hr0 : r = 0
    · have hnot : r ∉ Finset.Icc 1 m := by simp [hr0]
      rw [show S = Finset.Icc 1 m from Finset.erase_eq_of_notMem hnot, sum_Icc_one]
      omega
    · have hmem : r ∈ Finset.Icc 1 m := by
        rw [Finset.mem_Icc]
        omega
      have hadd := Finset.add_sum_erase (Finset.Icc 1 m) (fun k => k) hmem
      rw [sum_Icc_one] at hadd
      dsimp [S]
      omega
  have hS_mem : S ∈ (Finset.Icc 1 n).powerset.filter (fun T => ∑ k ∈ T, k = n) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hS_sub, hS_sum⟩
  have hprod_ge : (m - 1).factorial ≤ ∏ k ∈ S, k := by
    by_cases hr0 : r = 0
    · have hnot : r ∉ Finset.Icc 1 m := by simp [hr0]
      rw [show S = Finset.Icc 1 m from Finset.erase_eq_of_notMem hnot, prod_Icc_one]
      exact Nat.factorial_le (by omega)
    · have hmem : r ∈ Finset.Icc 1 m := by
        rw [Finset.mem_Icc]
        omega
      have hmul := Finset.mul_prod_erase (Finset.Icc 1 m) (fun k => k) hmem
      rw [prod_Icc_one] at hmul
      have hfac : m.factorial = m * (m - 1).factorial := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [Nat.factorial_succ]
        rw [show m - 1 + 1 = m by omega]
      dsimp [S]
      have hle : r * (m - 1).factorial ≤ r * ∏ k ∈ (Finset.Icc 1 m).erase r, k := by
        rw [hmul, hfac]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hle (by omega)
  have ha_ge : ((m - 1).factorial) ^ 5 ≤ a n := by
    calc ((m - 1).factorial) ^ 5
        ≤ (∏ k ∈ S, k) ^ 5 := Nat.pow_le_pow_left hprod_ge 5
      _ = ∏ k ∈ S, k ^ 5 := (Finset.prod_pow S 5 (fun k => k)).symm
      _ ≤ a n := Finset.single_le_sum (f := fun T => ∏ k ∈ T, k ^ 5) (fun _ _ => Nat.zero_le _) hS_mem
  have ha_pos : 1 ≤ a n := le_trans (Nat.one_le_pow 5 _ (Nat.factorial_pos _)) ha_ge
  refine ⟨ha_pos, ?_⟩
  have hlog_ge : 5 * Real.log ((m - 1).factorial : ℝ) ≤ Real.log (a n : ℝ) := by
    have hfac_pos : (0 : ℝ) < (((m - 1).factorial ^ 5 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
    have hle : (((m - 1).factorial ^ 5 : ℕ) : ℝ) ≤ (a n : ℝ) := Nat.cast_le.mpr ha_ge
    have h1 := Real.log_le_log hfac_pos hle
    rw [Nat.cast_pow, Real.log_pow] at h1
    simpa using h1
  have hfac_log := log_factorial_ge (m - 1) (by omega)
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) - 2 ≤ ((m - 1 : ℕ) : ℝ) := by
    have h2n : 2 * (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hnat : 2 * n ≤ (m + 1) * (m + 1) := by
        have h2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
        have hdiv : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2
        nlinarith
      exact_mod_cast (by simpa [sq] using hnat)
    have hsq : Real.sqrt (2 * (n : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) := by
      calc Real.sqrt (2 * (n : ℝ))
          ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt h2n
        _ = ((m + 1 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    rw [Nat.cast_sub (by omega)]
    push_cast at hsq ⊢
    linarith
  have hexp_le : Real.exp 1 ≤ Real.sqrt (2 * (n : ℝ)) - 2 := by
    have h5 : (5 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) by norm_num]
      apply Real.sqrt_le_sqrt
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hmono := mul_log_sub_mono hexp_le hsqrt_le
  have hfac_log' : ((m - 1 : ℕ) : ℝ) * (Real.log ((m - 1 : ℕ) : ℝ) - 1) ≤
      Real.log ((m - 1).factorial : ℝ) := by
    linarith
  linarith

private lemma card_mul_succ_le_two_sum (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  induction hcard : S.card generalizing S with
  | zero => simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set M := S.max' hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc 1 M := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨hS x hx, Finset.le_max' S x hx⟩
    have hM_ge : k + 1 ≤ M := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    set S' := S.erase M
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hM_mem, hcard]
      omega
    have hS'_ih := ih S' (fun x hx => hS x (Finset.mem_of_mem_erase hx)) hS'_card
    have hsum : M + ∑ x ∈ S', x = ∑ x ∈ S, x := Finset.add_sum_erase S (fun x => x) hM_mem
    nlinarith

private lemma prod_term_le (n : ℕ) (hn : 20 ≤ n) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 n) (hS_sum : ∑ x ∈ S, x = n) :
    ((∏ x ∈ S, x ^ 5 : ℕ) : ℝ) ≤
      Real.exp (5 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : ∀ x ∈ S, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hS_sub hx)).1
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS_sum
    omega
  set k := S.card
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hk_sq : (k : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    have hnat := card_mul_succ_le_two_sum S hS_pos
    rw [hS_sum] at hnat
    have hsq : (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
      have : k * k ≤ 2 * n := by nlinarith
      exact_mod_cast (by simpa [sq] using this)
    calc (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq hk_pos.le).symm
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hsq
  have hlog_prod : Real.log (∏ x ∈ S, (x : ℝ)) ≤ (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
    have hx_ne : ∀ x ∈ S, (x : ℝ) ≠ 0 := fun x hx =>
      (Nat.cast_pos.mpr (by have := hS_pos x hx; omega)).ne'
    rw [Real.log_prod hx_ne]
    set μ := (n : ℝ) / (k : ℝ)
    have hμ_pos : 0 < μ := div_pos hn_pos hk_pos
    have hle : ∑ x ∈ S, Real.log ((x : ℝ) / μ) ≤ ∑ x ∈ S, ((x : ℝ) / μ - 1) := by
      apply Finset.sum_le_sum
      intro x hx
      have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by have := hS_pos x hx; omega)
      exact Real.log_le_sub_one_of_pos (div_pos hxpos hμ_pos)
    have hL : ∑ x ∈ S, Real.log ((x : ℝ) / μ) =
        (∑ x ∈ S, Real.log (x : ℝ)) - (k : ℝ) * Real.log μ := by
      have : ∑ x ∈ S, Real.log ((x : ℝ) / μ) =
          ∑ x ∈ S, (Real.log (x : ℝ) - Real.log μ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Real.log_div (hx_ne x hx) hμ_pos.ne'
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hR : ∑ x ∈ S, ((x : ℝ) / μ - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsumR : ∑ x ∈ S, (x : ℝ) = (n : ℝ) := by rw [← Nat.cast_sum, hS_sum]
      rw [hsumR]
      dsimp [μ]
      field_simp [hn_pos.ne', hk_pos.ne']
      ring
    linarith
  set v := Real.sqrt (2 * (n : ℝ))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hv_le : v ≤ (n : ℝ) / 3 := by
    have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : 2 * (n : ℝ) ≤ ((n : ℝ) / 3) ^ 2 := by nlinarith
    calc v ≤ Real.sqrt (((n : ℝ) / 3) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (n : ℝ) / 3 := Real.sqrt_sq (by linarith)
  have hmono : (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ v * Real.log ((n : ℝ) / v) := by
    have hlog_nv : 1 ≤ Real.log ((n : ℝ) / v) := by
      have h3 : Real.exp 1 ≤ (n : ℝ) / v := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h3le : (3 : ℝ) ≤ (n : ℝ) / v := by
          rw [le_div_iff₀ hv_pos]
          linarith
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h3
    have hlog_vk : Real.log (v / (k : ℝ)) ≤ v / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hv_pos hk_pos)
    have hmul : (k : ℝ) * Real.log (v / (k : ℝ)) ≤ v - (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_vk hk_pos.le
      have hsimp : (k : ℝ) * (v / (k : ℝ) - 1) = v - (k : ℝ) := by
        field_simp [hk_pos.ne']
      linarith
    have hsplit : Real.log ((n : ℝ) / (k : ℝ)) =
        Real.log ((n : ℝ) / v) + Real.log (v / (k : ℝ)) := by
      rw [← Real.log_mul (div_pos hn_pos hv_pos).ne' (div_pos hv_pos hk_pos).ne']
      congr 1
      field_simp [hv_pos.ne', hk_pos.ne']
    rw [hsplit]
    have hnonneg : 0 ≤ (v - (k : ℝ)) * (Real.log ((n : ℝ) / v) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hsimp_v : v * Real.log ((n : ℝ) / v) ≤
      Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) := by
    have hv_eq : v = 2 * Real.sqrt ((n : ℝ) / 2) := by
      dsimp [v]
      have h1 : 2 * (n : ℝ) = 4 * ((n : ℝ) / 2) := by ring
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hdiv : (n : ℝ) / v = Real.sqrt ((n : ℝ) / 2) := by
      rw [hv_eq, div_eq_iff (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))).ne']
      have hsq : Real.sqrt ((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2) = (n : ℝ) / 2 :=
        Real.mul_self_sqrt (by linarith)
      linarith
    rw [hdiv, hv_eq, Real.log_sqrt (by linarith)]
    have hlog_le : Real.log ((n : ℝ) / 2) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hsq_nonneg : 0 ≤ Real.sqrt ((n : ℝ) / 2) := Real.sqrt_nonneg _
    nlinarith
  have hprod_pos : 0 < ∏ x ∈ S, (x : ℝ) :=
    Finset.prod_pos (fun x hx => Nat.cast_pos.mpr (by have := hS_pos x hx; omega))
  have hlog_5 : Real.log (((∏ x ∈ S, x ^ 5 : ℕ) : ℝ)) ≤
      5 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) := by
    have hcast : ((∏ x ∈ S, x ^ 5 : ℕ) : ℝ) = (∏ x ∈ S, (x : ℝ)) ^ 5 := by
      push_cast
      rw [Finset.prod_pow]
    rw [hcast, Real.log_pow]
    linarith
  have hpos5 : (0 : ℝ) < ((∏ x ∈ S, x ^ 5 : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_pos (fun x hx => pow_pos (Nat.cast_pos.mpr (by have := hS_pos x hx; omega)) 5)
  calc ((∏ x ∈ S, x ^ 5 : ℕ) : ℝ)
      = Real.exp (Real.log ((∏ x ∈ S, x ^ 5 : ℕ) : ℝ)) := (Real.exp_log hpos5).symm
    _ ≤ Real.exp (5 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ))) :=
        Real.exp_le_exp.mpr hlog_5

private lemma geom_sum_Icc_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ x ∈ Finset.Icc 1 n, q ^ x ≤ q / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q]
  suffices h : (∑ x ∈ Finset.Icc 1 n, q ^ x) * (1 - q) = q - q ^ (n + 1) by
    have : 0 ≤ q ^ (n + 1) := pow_nonneg hq0 _
    linarith
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

private lemma card_partitions_le (n : ℕ) (hn : 1 ≤ n) :
    (((Finset.Icc 1 n).powerset.filter (fun S => ∑ k ∈ S, k = n)).card : ℝ) ≤
      Real.exp (2 * Real.sqrt (n : ℝ)) := by
  set P := (Finset.Icc 1 n).powerset.filter (fun S => ∑ k ∈ S, k = n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set c := 1 / Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := div_pos one_pos hsq_pos
  have hstep1 : (P.card : ℝ) * Real.exp (-c * (n : ℝ)) =
      ∑ S ∈ P, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) := by
    symm
    calc ∑ S ∈ P, ∏ x ∈ S, Real.exp (-c * (x : ℝ))
        = ∑ S ∈ P, Real.exp (-c * (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [← Real.exp_sum, ← Finset.mul_sum]
          have hsum : ∑ x ∈ S, (x : ℝ) = (n : ℝ) := by
            rw [← Nat.cast_sum, (Finset.mem_filter.mp hS).2]
          rw [hsum]
      _ = (P.card : ℝ) * Real.exp (-c * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hstep2 : ∑ S ∈ P, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) ≤
      ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro S _ _
    exact Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hstep3 : ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) =
      ∏ x ∈ Finset.Icc 1 n, (1 + Real.exp (-c * (x : ℝ))) := by
    rw [Finset.prod_one_add]
  have hstep4 : ∏ x ∈ Finset.Icc 1 n, (1 + Real.exp (-c * (x : ℝ))) ≤
      Real.exp (∑ x ∈ Finset.Icc 1 n, Real.exp (-c * (x : ℝ))) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro x _
      linarith [Real.exp_pos (-c * (x : ℝ))]
    · intro x _
      linarith [Real.add_one_le_exp (Real.exp (-c * (x : ℝ)))]
  have hstep5 : ∑ x ∈ Finset.Icc 1 n, Real.exp (-c * (x : ℝ)) ≤ 1 / c := by
    set q := Real.exp (-c)
    have hq0 : 0 < q := Real.exp_pos (-c)
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpow : ∑ x ∈ Finset.Icc 1 n, Real.exp (-c * (x : ℝ)) =
        ∑ x ∈ Finset.Icc 1 n, q ^ x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hpow]
    have hgeom := geom_sum_Icc_le q hq0.le hq1 n
    have hq_le : q / (1 - q) ≤ 1 / c := by
      have h1q : 0 < 1 - q := by linarith
      rw [div_le_div_iff₀ h1q hc_pos]
      have hexp : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
      have hmul := mul_le_mul_of_nonneg_left hexp hq0.le
      have hqexp : q * Real.exp c = 1 := by
        dsimp [q]
        rw [← Real.exp_add]
        simp
      nlinarith
    linarith
  have hcomb : (P.card : ℝ) * Real.exp (-c * (n : ℝ)) ≤ Real.exp (1 / c) := by
    calc (P.card : ℝ) * Real.exp (-c * (n : ℝ))
        = ∑ S ∈ P, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) := hstep1
      _ ≤ ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) := hstep2
      _ = ∏ x ∈ Finset.Icc 1 n, (1 + Real.exp (-c * (x : ℝ))) := hstep3
      _ ≤ Real.exp (∑ x ∈ Finset.Icc 1 n, Real.exp (-c * (x : ℝ))) := hstep4
      _ ≤ Real.exp (1 / c) := Real.exp_le_exp.mpr hstep5
  have hfin : (P.card : ℝ) ≤ Real.exp (c * (n : ℝ) + 1 / c) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (c * (n : ℝ))).le
    have hL : (P.card : ℝ) * Real.exp (-c * (n : ℝ)) * Real.exp (c * (n : ℝ)) = (P.card : ℝ) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    have hR : Real.exp (1 / c) * Real.exp (c * (n : ℝ)) = Real.exp (c * (n : ℝ) + 1 / c) := by
      rw [← Real.exp_add, add_comm]
    linarith
  have harg : c * (n : ℝ) + 1 / c = 2 * Real.sqrt (n : ℝ) := by
    dsimp [c]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hsq_pos.ne']
    linarith
  rwa [harg] at hfin

private lemma upper_bound_a (n : ℕ) (hn : 20 ≤ n) :
    Real.log (a n : ℝ) ≤
      5 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) + 2 * Real.sqrt (n : ℝ) := by
  set P := (Finset.Icc 1 n).powerset.filter (fun S => ∑ k ∈ S, k = n)
  set B := Real.exp (5 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)))
  have ha_pos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (by have := (lower_bound_a n hn).1; omega)
  have ha_le : (a n : ℝ) ≤ (P.card : ℝ) * B := by
    have hcast : (a n : ℝ) = ∑ S ∈ P, ((∏ x ∈ S, x ^ 5 : ℕ) : ℝ) := by
      simp [a, P]
    rw [hcast]
    calc ∑ S ∈ P, ((∏ x ∈ S, x ^ 5 : ℕ) : ℝ)
        ≤ ∑ _S ∈ P, B := by
          apply Finset.sum_le_sum
          intro S hS
          rw [Finset.mem_filter, Finset.mem_powerset] at hS
          exact prod_term_le n hn S hS.1 hS.2
      _ = (P.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_partitions_le n (by omega)
  have ha_exp : (a n : ℝ) ≤
      Real.exp (5 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) + 2 * Real.sqrt (n : ℝ)) := by
    calc (a n : ℝ)
        ≤ (P.card : ℝ) * B := ha_le
      _ ≤ Real.exp (2 * Real.sqrt (n : ℝ)) * B :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = Real.exp (5 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) + 2 * Real.sqrt (n : ℝ)) := by
          dsimp [B]
          rw [← Real.exp_add, add_comm]
  have hlog := Real.log_le_log ha_pos ha_exp
  rwa [Real.log_exp] at hlog

theorem main_proof : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => Real.log (a n : ℝ))
    (fun n : ℕ => 5 * Real.sqrt ((n : ℝ) / 2) * (Real.log (2 * (n : ℝ)) - 2)) := by
  set g : ℕ → ℝ := fun n => 5 * Real.sqrt ((n : ℝ) / 2) * (Real.log (2 * (n : ℝ)) - 2)
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) Filter.atTop Filter.atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  have hdenom_atTop : Filter.Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) - 2) Filter.atTop Filter.atTop :=
    hlog_atTop.atTop_add tendsto_const_nhds
  have hinv_denom : Filter.Tendsto (fun n : ℕ => (Real.log (2 * (n : ℝ)) - 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hdenom_atTop
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ))) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr (fun b => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (b ^ 2 / 2)
    refine ⟨N, fun n hn => ?_⟩
    have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hsq : b ^ 2 ≤ 2 * (n : ℝ) := by linarith
    calc b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hsq
  have hr_zero : Filter.Tendsto (fun n : ℕ => 2 / Real.sqrt (2 * (n : ℝ))) Filter.atTop (nhds 0) := by
    have := (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using this
  have hupper_lim : Filter.Tendsto
      (fun n : ℕ => 1 + (2 + 2 * Real.sqrt 2 / 5) * (Real.log (2 * (n : ℝ)) - 2)⁻¹)
      Filter.atTop (nhds 1) := by
    have := (hinv_denom.const_mul (2 + 2 * Real.sqrt 2 / 5)).const_add (1 : ℝ)
    simpa using this
  have hlower_lim : Filter.Tendsto
      (fun n : ℕ => 2 * (1 - 2 / Real.sqrt (2 * (n : ℝ))) *
        ((1 / 2 : ℝ) + Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) * (Real.log (2 * (n : ℝ)) - 2)⁻¹))
      Filter.atTop (nhds 1) := by
    have h1mr : Filter.Tendsto (fun n : ℕ => 1 - 2 / Real.sqrt (2 * (n : ℝ))) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_zero
    have hlog1mr : Filter.Tendsto (fun n : ℕ => Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ)))) Filter.atTop (nhds 0) := by
      have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1mr
      simpa [Function.comp_def] using this
    have hprod : Filter.Tendsto
        (fun n : ℕ => Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) * (Real.log (2 * (n : ℝ)) - 2)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using hlog1mr.mul hinv_denom
    have hinner : Filter.Tendsto
        (fun n : ℕ => (1 / 2 : ℝ) + Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) * (Real.log (2 * (n : ℝ)) - 2)⁻¹)
        Filter.atTop (nhds (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hprod
    have hall := (h1mr.const_mul (2 : ℝ)).mul hinner
    simpa using hall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨20, fun n hn => ?_⟩
    have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_gt2 : 2 < Real.log (2 * (n : ℝ)) := by
      have he2 : Real.exp 2 < 2 * (n : ℝ) := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have hlt := Real.log_lt_log (Real.exp_pos 2) he2
      rwa [Real.log_exp] at hlt
    have hsq2_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by linarith)
    have hg_pos : 0 < g n := mul_pos (mul_pos (by norm_num) hsq_pos) (by linarith)
    have hlb := (lower_bound_a n hn).2
    have hsq_rel : Real.sqrt (2 * (n : ℝ)) = 2 * Real.sqrt ((n : ℝ) / 2) := by
      have h1 : 2 * (n : ℝ) = 4 * ((n : ℝ) / 2) := by ring
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have h1mr_pos : 0 < 1 - 2 / Real.sqrt (2 * (n : ℝ)) := by
      have h5 : (5 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
        rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) by norm_num]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [sub_pos, div_lt_one hsq2_pos]
      linarith
    have hrewrite :
        2 * (1 - 2 / Real.sqrt (2 * (n : ℝ))) *
          ((1 / 2 : ℝ) + Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) * (Real.log (2 * (n : ℝ)) - 2)⁻¹) =
        5 * ((Real.sqrt (2 * (n : ℝ)) - 2) * (Real.log (Real.sqrt (2 * (n : ℝ)) - 2) - 1)) / g n := by
      have hsub : Real.sqrt (2 * (n : ℝ)) - 2 =
          Real.sqrt (2 * (n : ℝ)) * (1 - 2 / Real.sqrt (2 * (n : ℝ))) := by
        field_simp [hsq2_pos.ne']
      have hlog_sub : Real.log (Real.sqrt (2 * (n : ℝ)) - 2) - 1 =
          (Real.log (2 * (n : ℝ)) - 2) / 2 + Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) := by
        rw [hsub, Real.log_mul hsq2_pos.ne' h1mr_pos.ne', Real.log_sqrt (by linarith)]
        ring
      rw [hlog_sub, hsub]
      dsimp [g]
      rw [hsq_rel, ← div_eq_mul_inv]
      have hden_ne : Real.log (2 * (n : ℝ)) - 2 ≠ 0 := by linarith
      field_simp [hsq_pos.ne', hden_ne]
    rw [hrewrite]
    exact div_le_div_of_nonneg_right hlb hg_pos.le
  · rw [Filter.eventually_atTop]
    refine ⟨20, fun n hn => ?_⟩
    have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_gt2 : 2 < Real.log (2 * (n : ℝ)) := by
      have he2 : Real.exp 2 < 2 * (n : ℝ) := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have hlt := Real.log_lt_log (Real.exp_pos 2) he2
      rwa [Real.log_exp] at hlt
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by linarith)
    have hg_pos : 0 < g n := mul_pos (mul_pos (by norm_num) hsq_pos) (by linarith)
    have hub := upper_bound_a n hn
    have hsq_n : Real.sqrt (n : ℝ) = Real.sqrt 2 * Real.sqrt ((n : ℝ) / 2) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hrewrite :
        (5 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) + 2 * Real.sqrt (n : ℝ)) / g n =
        1 + (2 + 2 * Real.sqrt 2 / 5) * (Real.log (2 * (n : ℝ)) - 2)⁻¹ := by
      have hden_ne : Real.log (2 * (n : ℝ)) - 2 ≠ 0 := by linarith
      dsimp [g]
      rw [hsq_n, div_eq_iff (mul_pos (mul_pos (by norm_num) hsq_pos) (by linarith)).ne']
      have hmul_inv : (Real.log (2 * (n : ℝ)) - 2)⁻¹ * (Real.log (2 * (n : ℝ)) - 2) = 1 :=
        inv_mul_cancel₀ hden_ne
      linear_combination (5 * Real.sqrt ((n : ℝ) / 2) * (2 + 2 * Real.sqrt 2 / 5)) * hmul_inv.symm
    rw [← hrewrite]
    exact div_le_div_of_nonneg_right hub hg_pos.le

end OMA.S_oeis_a265842

theorem OMA.solution : type_of% @OMA.S_oeis_a265842.main :=
  OMA.S_oeis_a265842.main_proof
