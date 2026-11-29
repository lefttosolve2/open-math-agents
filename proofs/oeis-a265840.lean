import OMAStatements.S_oeis_a265840

/-!
# Proof of OEIS A265840 Asymptotic

We prove that `log (a n) ~ 3 * sqrt (n / 2) * (log (2 * n) - 2)` as `n -> infinity`,
where `a n` is the sum of `prod_{k in S} k^3` over subsets `S` of `{1..n}` with `sum S = n`.

The proof is an elementary squeeze:
1. Lower bound: for `n >= 15`, pick `m` with `m*(m-1)/2 < n <= m*(m+1)/2` and let
   `S = Icc 1 m \ {m*(m+1)/2 - n}`. Then `S` has sum `n` and `a n >= ((m - 1)!)^3`.
   An elementary induction gives `M * log M - M + 1 <= log (M!)`.
2. Upper bound: for `n >= 20`, any subset `S` of `{1..n}` with sum `n` has size
   `k <= sqrt (2 * n) <= n / 3`. By `log u <= u - 1` (AM-GM in log form) and monotonicity of
   `t * log (n / t)` on `(0, n / 3]`, each term is at most `exp (3 * sqrt (n / 2) * log (2 * n))`.
   A generating-function bound at `c = 1 / sqrt n` shows there are at most `exp (2 * sqrt n)`
   such subsets.
3. Squeeze the ratio `log (a n) / (3 * sqrt (n / 2) * (log (2 * n) - 2))` to `1`.
-/

open scoped Topology
open Filter Finset

namespace OMA.P_oeis_a265840

private noncomputable def g (n : ℕ) : ℝ :=
  3 * Real.sqrt ((n : ℝ) / 2) * (Real.log (2 * (n : ℝ)) - 2)

private lemma log_factorial_ge (M : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 ≤ Real.log (M.factorial : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, Real.log_mul (ne_of_gt hk1_pos) (by positivity)]
      have hih := ih hk1
      have hlog : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by positivity) hk_pos)
      rw [Real.log_div (by positivity) (ne_of_gt hk_pos)] at hlog
      have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
        have h1 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by
          field_simp
          ring
        calc
          (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))
              ≤ (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hlog (le_of_lt hk_pos)
          _ = 1 := h1
      push_cast
      linarith

private lemma sum_Icc_id (m : ℕ) : (Finset.Icc 1 m).sum id = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [id]
    have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

private lemma prod_Icc_id (m : ℕ) : (Finset.Icc 1 m).prod id = m.factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
    rfl

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma lower_bound (n : ℕ) (hn : 15 ≤ n) :
    3 * (Real.sqrt (2 * (n : ℝ)) - 2) * (Real.log (Real.sqrt (2 * (n : ℝ)) - 2) - 1) ≤
      Real.log (OMA.S_oeis_a265840.a n : ℝ) ∧
    (0 : ℝ) < (OMA.S_oeis_a265840.a n : ℝ) := by
  set t := Nat.sqrt (2 * n)
  set m := if n ≤ t * (t + 1) / 2 then t else t + 1
  have ht_le : t * t ≤ 2 * n := Nat.sqrt_le (2 * n)
  have ht_gt : 2 * n < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (2 * n)
  have ht4 : 4 ≤ t := by
    have : 4 * 4 ≤ 2 * n := by omega
    exact Nat.le_sqrt.mpr this
  have hm_ge : 4 ≤ m := by
    dsimp [m]
    split_ifs <;> omega
  have hm_upper : n ≤ m * (m + 1) / 2 := by
    dsimp [m]
    split_ifs with h
    · exact h
    · have : 2 * n ≤ (t + 1) * (t + 1 + 1) := by nlinarith
      omega
  have hm_lower : m * (m - 1) / 2 < n := by
    dsimp [m]
    split_ifs with h
    · have h1 : t * (t - 1) + t = t * t := by
        cases t with
        | zero => omega
        | succ k => simp; ring
      omega
    · have h1 : (t + 1) * (t + 1 - 1) = t * (t + 1) := by simp [mul_comm]
      rw [h1]
      omega
  have hm_le_n : m ≤ n := by
    have ht_lt : t < n := by
      by_contra h
      push Not at h
      nlinarith
    dsimp [m]
    split_ifs <;> omega
  set r := m * (m + 1) / 2 - n
  have hr_lt : r < m := by
    have hdiff : m * (m + 1) = m * (m - 1) + 2 * m := by
      cases m with
      | zero => omega
      | succ k => simp; ring
    omega
  set S : Finset ℕ := (Finset.Icc 1 m).erase r
  have hS_sub : S ⊆ Finset.Icc 1 n := by
    intro x hx
    have hx' := Finset.mem_of_mem_erase hx
    simp only [Finset.mem_Icc] at hx' ⊢
    omega
  have hS_sum : S.sum id = n := by
    by_cases hr0 : r = 0
    · have h0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
      have hS_eq : S = Finset.Icc 1 m := by
        dsimp [S]
        rw [hr0, Finset.erase_eq_of_notMem h0]
      rw [hS_eq, sum_Icc_id]
      omega
    · have hr_mem : r ∈ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      have hadd := Finset.add_sum_erase (Finset.Icc 1 m) id hr_mem
      rw [sum_Icc_id] at hadd
      change r + S.sum id = m * (m + 1) / 2 at hadd
      omega
  have hS_mem : S ∈ (Finset.Icc 1 n).powerset.filter (fun T : Finset ℕ => T.sum id = n) := by
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hS_sub, hS_sum⟩
  have ha_ge : S.prod (fun k : ℕ => k ^ 3) ≤ OMA.S_oeis_a265840.a n := by
    unfold OMA.S_oeis_a265840.a
    exact Finset.single_le_sum (f := fun T : Finset ℕ => T.prod (fun k : ℕ => k ^ 3))
      (fun _ _ => Nat.zero_le _) hS_mem
  have hprod_ge : (m - 1).factorial ≤ S.prod id := by
    by_cases hr0 : r = 0
    · have h0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
      have hS_eq : S = Finset.Icc 1 m := by
        dsimp [S]
        rw [hr0, Finset.erase_eq_of_notMem h0]
      rw [hS_eq, prod_Icc_id]
      exact Nat.factorial_le (by omega)
    · have hr_mem : r ∈ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      have hmul := Finset.mul_prod_erase (Finset.Icc 1 m) id hr_mem
      rw [prod_Icc_id] at hmul
      change r * S.prod id = m.factorial at hmul
      have hm_fac : m.factorial = m * (m - 1).factorial := by
        cases hm : m with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      rw [hm_fac] at hmul
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have h1 : r * (m - 1).factorial ≤ r * S.prod id := by
        calc
          r * (m - 1).factorial ≤ m * (m - 1).factorial :=
            Nat.mul_le_mul_right _ (le_of_lt hr_lt)
          _ = r * S.prod id := hmul.symm
      exact Nat.le_of_mul_le_mul_left h1 hr_pos
  have ha_ge_fac : ((m - 1).factorial) ^ 3 ≤ OMA.S_oeis_a265840.a n := by
    calc
      ((m - 1).factorial) ^ 3 ≤ (S.prod id) ^ 3 := Nat.pow_le_pow_left hprod_ge 3
      _ = S.prod (fun k : ℕ => k ^ 3) := by
        rw [← Finset.prod_pow]
        rfl
      _ ≤ OMA.S_oeis_a265840.a n := ha_ge
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a265840.a n : ℝ) := by
    have h1 : 0 < ((m - 1).factorial) ^ 3 := by positivity
    have h2 : 0 < OMA.S_oeis_a265840.a n := lt_of_lt_of_le h1 ha_ge_fac
    exact Nat.cast_pos.mpr h2
  refine ⟨?_, ha_pos⟩
  have hlog_ge : 3 * Real.log (((m - 1).factorial : ℕ) : ℝ) ≤
      Real.log (OMA.S_oeis_a265840.a n : ℝ) := by
    have hcast : ((((m - 1).factorial : ℕ) : ℝ) ^ 3) ≤ (OMA.S_oeis_a265840.a n : ℝ) := by
      exact_mod_cast ha_ge_fac
    have h1 := Real.log_le_log (by positivity) hcast
    rwa [Real.log_pow] at h1
  have hfac_log := log_factorial_ge (m - 1) (by omega)
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) - 2 ≤ ((m - 1 : ℕ) : ℝ) := by
    have h2n : 2 * n ≤ (m + 1) * (m + 1) := by
      have : 2 * n ≤ m * (m + 1) := by omega
      nlinarith
    have h2n_r : 2 * (n : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      have : (2 * n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h2n
      push_cast at this
      nlinarith
    have hsq : Real.sqrt (2 * (n : ℝ)) ≤ (m : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact Real.sqrt_le_sqrt h2n_r
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    linarith
  have h3_le : (3 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) - 2 := by
    have h25 : (25 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h5 : (5 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      have hsq25 : Real.sqrt 25 ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt h25
      rwa [show Real.sqrt 25 = 5 by norm_num] at hsq25
    linarith
  have hlog3 : (1 : ℝ) ≤ Real.log (Real.sqrt (2 * (n : ℝ)) - 2) := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (Real.sqrt (2 * (n : ℝ)) - 2) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans exp_one_le_three h3_le)
    rwa [Real.log_exp] at h1
  have hmono : (Real.sqrt (2 * (n : ℝ)) - 2) * (Real.log (Real.sqrt (2 * (n : ℝ)) - 2) - 1) ≤
      ((m - 1 : ℕ) : ℝ) * (Real.log ((m - 1 : ℕ) : ℝ) - 1) := by
    apply mul_le_mul hsqrt_le _ (by linarith) (by positivity)
    have := Real.log_le_log (by linarith) hsqrt_le
    linarith
  linarith

private lemma card_mul_succ_le_two_sum (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) ≤ 2 * S.sum id := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk : k = 0
    · subst hk
      simp
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hsub : S ⊆ Finset.Icc 1 m := by
        intro x hx
        simp only [Finset.mem_Icc]
        exact ⟨hS x hx, Finset.le_max' S x hx⟩
      have hk_le_m : k ≤ m := by
        calc
          k = S.card := hn.symm
          _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
          _ = m := by simp
      set S' := S.erase m
      have hS'_card : S'.card = k - 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hn]
      have hih := ih (k - 1) (by omega) S' (fun x hx => hS x (Finset.mem_of_mem_erase hx)) hS'_card
      have hsum : S.sum id = m + S'.sum id := by
        rw [← Finset.add_sum_erase S id hm_mem]
        rfl
      rw [hsum]
      have hstep : (k - 1) * (k - 1 + 1) + 2 * k = k * (k + 1) := by
        cases k with
        | zero => omega
        | succ j => simp; ring
      omega

private lemma log_prod_le_card_mul_log (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) (hne : S.Nonempty) :
    Real.log (S.prod (fun x : ℕ => (x : ℝ))) ≤
      (S.card : ℝ) * Real.log (((S.sum id : ℕ) : ℝ) / (S.card : ℝ)) := by
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hsum_pos : (0 : ℝ) < ((S.sum id : ℕ) : ℝ) := by
    obtain ⟨x, hx⟩ := hne
    have hx1 : 1 ≤ x := hS x hx
    have hle : x ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hle)
  set μ : ℝ := ((S.sum id : ℕ) : ℝ) / (S.card : ℝ)
  have hμ_pos : 0 < μ := div_pos hsum_pos hk_pos
  have hprod_pos : ∀ x ∈ S, (x : ℝ) ≠ 0 := by
    intro x hx
    have := hS x hx
    positivity
  rw [Real.log_prod hprod_pos]
  have hterm : ∀ x ∈ S, Real.log (x : ℝ) - Real.log μ ≤ (x : ℝ) / μ - 1 := by
    intro x hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hS x hx))
    rw [← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hμ_pos)]
    exact Real.log_le_sub_one_of_pos (div_pos hx_pos hμ_pos)
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum_le
  have hcast_sum : ∑ x ∈ S, (x : ℝ) = ((S.sum id : ℕ) : ℝ) := by
    simp [Nat.cast_sum]
  rw [hcast_sum] at hsum_le
  have hdiv : ((S.sum id : ℕ) : ℝ) / μ = (S.card : ℝ) := by
    dsimp [μ]
    field_simp
  linarith

private lemma mul_log_div_mono {n t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ n / 3) :
    t * Real.log (n / t) ≤ s * Real.log (n / s) := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht hts
  have hn_pos : 0 < n := by linarith
  have hlog_st : Real.log (s / t) ≤ s / t - 1 := Real.log_le_sub_one_of_pos (div_pos hs_pos ht)
  have hdiff : Real.log (n / t) - Real.log (n / s) = Real.log (s / t) := by
    rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt ht),
      Real.log_div (ne_of_gt hn_pos) (ne_of_gt hs_pos),
      Real.log_div (ne_of_gt hs_pos) (ne_of_gt ht)]
    ring
  have h1 : t * (Real.log (n / t) - Real.log (n / s)) ≤ s - t := by
    rw [hdiff]
    calc
      t * Real.log (s / t) ≤ t * (s / t - 1) := mul_le_mul_of_nonneg_left hlog_st (le_of_lt ht)
      _ = s - t := by field_simp
  have hlog_ge : (1 : ℝ) ≤ Real.log (n / s) := by
    have h3 : (3 : ℝ) ≤ n / s := by
      rw [le_div_iff₀ hs_pos]
      linarith
    have hle : Real.log (Real.exp 1) ≤ Real.log (n / s) :=
      Real.log_le_log (Real.exp_pos 1) (le_trans exp_one_le_three h3)
    rwa [Real.log_exp] at hle
  have h2 : s - t ≤ (s - t) * Real.log (n / s) := by
    nlinarith
  linarith

private lemma term_upper_bound (n : ℕ) (hn : 20 ≤ n) (S : Finset ℕ)
    (hS : S ∈ (Finset.Icc 1 n).powerset.filter (fun T : Finset ℕ => T.sum id = n)) :
    ((S.prod (fun k : ℕ => k ^ 3) : ℕ) : ℝ) ≤
      Real.exp (3 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ))) := by
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hS_sub, hS_sum⟩ := hS
  have hS_pos : ∀ x ∈ S, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hS_sub hx)).1
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    simp at hS_sum
    omega
  have hk_sq : S.card * S.card ≤ 2 * n := by
    have h1 := card_mul_succ_le_two_sum S hS_pos
    rw [hS_sum] at h1
    nlinarith
  have hk_le_sqrt : (S.card : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    have h1 : ((S.card : ℝ)) ^ 2 ≤ 2 * (n : ℝ) := by
      have : (S.card * S.card : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast hk_sq
      nlinarith
    rw [← Real.sqrt_sq (Nat.cast_nonneg S.card)]
    exact Real.sqrt_le_sqrt h1
  have hsqrt_le : Real.sqrt (2 * (n : ℝ)) ≤ (n : ℝ) / 3 := by
    have hn_r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 2 * (n : ℝ) ≤ ((n : ℝ) / 3) ^ 2 := by nlinarith
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (n : ℝ) / 3)]
    exact Real.sqrt_le_sqrt h1
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hlog_prod := log_prod_le_card_mul_log S hS_pos hne
  rw [hS_sum] at hlog_prod
  have hmono := mul_log_div_mono hk_pos hk_le_sqrt hsqrt_le
  have hprod_pos : (0 : ℝ) < S.prod (fun x : ℕ => (x : ℝ)) :=
    Finset.prod_pos (fun x hx => Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hS_pos x hx)))
  have hlog_rhs : Real.sqrt (2 * (n : ℝ)) * Real.log ((n : ℝ) / Real.sqrt (2 * (n : ℝ))) ≤
      Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv_eq : (n : ℝ) / Real.sqrt (2 * (n : ℝ)) = Real.sqrt ((n : ℝ) / 2) := by
      rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
      rw [← Real.sqrt_mul (by positivity)]
      have : (n : ℝ) / 2 * (2 * (n : ℝ)) = (n : ℝ) ^ 2 := by ring
      rw [this, Real.sqrt_sq (le_of_lt hn_pos)]
    rw [hdiv_eq, Real.log_sqrt (by positivity)]
    have hsq_eq : Real.sqrt (2 * (n : ℝ)) / 2 = Real.sqrt ((n : ℝ) / 2) := by
      rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have hlog_le : Real.log ((n : ℝ) / 2) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    calc
      Real.sqrt (2 * (n : ℝ)) * (Real.log ((n : ℝ) / 2) / 2)
          = (Real.sqrt (2 * (n : ℝ)) / 2) * Real.log ((n : ℝ) / 2) := by ring
      _ = Real.sqrt ((n : ℝ) / 2) * Real.log ((n : ℝ) / 2) := by rw [hsq_eq]
      _ ≤ Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
  have hlog3 : Real.log (S.prod (fun k : ℕ => ((k : ℝ) ^ 3))) ≤
      3 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) := by
    have hpow : S.prod (fun k : ℕ => ((k : ℝ) ^ 3)) = (S.prod (fun k : ℕ => (k : ℝ))) ^ 3 := by
      rw [Finset.prod_pow]
    rw [hpow, Real.log_pow]
    linarith
  have hcast : ((S.prod (fun k : ℕ => k ^ 3) : ℕ) : ℝ) = S.prod (fun k : ℕ => ((k : ℝ) ^ 3)) := by
    simp
  rw [hcast]
  have hpos3 : (0 : ℝ) < S.prod (fun k : ℕ => ((k : ℝ) ^ 3)) := by
    rw [Finset.prod_pow]
    exact pow_pos hprod_pos 3
  rw [← Real.exp_log hpos3]
  exact Real.exp_le_exp.mpr hlog3

private lemma geom_sum_Icc_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ x ∈ Finset.Icc 1 n, q ^ x ≤ q / (1 - q) := by
  have hmul : (1 - q) * ∑ x ∈ Finset.Icc 1 n, q ^ x = q - q ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  have hle : (1 - q) * ∑ x ∈ Finset.Icc 1 n, q ^ x ≤ q := by
    rw [hmul]
    have : 0 ≤ q ^ (n + 1) := pow_nonneg hq0 _
    linarith
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma card_partitions_le (n : ℕ) (hn : 1 ≤ n) :
    (((Finset.Icc 1 n).powerset.filter (fun S : Finset ℕ => S.sum id = n)).card : ℝ) ≤
      Real.exp (2 * Real.sqrt (n : ℝ)) := by
  set P := (Finset.Icc 1 n).powerset.filter (fun S : Finset ℕ => S.sum id = n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set c : ℝ := 1 / Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := div_pos one_pos hsqrt_pos
  have hsum_P : (P.card : ℝ) * Real.exp (-c * (n : ℝ)) =
      ∑ S ∈ P, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    symm
    apply Finset.sum_congr rfl
    intro S hS
    rw [← Real.exp_sum, ← Finset.mul_sum]
    have hS_sum : S.sum id = n := (Finset.mem_filter.mp hS).2
    have hcast : ∑ x ∈ S, (x : ℝ) = (n : ℝ) := by
      rw [← hS_sum]
      simp [Nat.cast_sum]
    rw [hcast]
  have hle_powerset : ∑ S ∈ P, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) ≤
      ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
  have hprod_eq : ∑ S ∈ (Finset.Icc 1 n).powerset, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) =
      ∏ x ∈ Finset.Icc 1 n, (1 + Real.exp (-c * (x : ℝ))) := by
    rw [Finset.prod_one_add]
  have hprod_le : ∏ x ∈ Finset.Icc 1 n, (1 + Real.exp (-c * (x : ℝ))) ≤
      Real.exp (∑ x ∈ Finset.Icc 1 n, Real.exp (-c * (x : ℝ))) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro x _
      positivity
    · intro x _
      linarith [Real.add_one_le_exp (Real.exp (-c * (x : ℝ)))]
  have hgeom : ∑ x ∈ Finset.Icc 1 n, Real.exp (-c * (x : ℝ)) ≤ 1 / c := by
    have hrew : ∑ x ∈ Finset.Icc 1 n, Real.exp (-c * (x : ℝ)) =
        ∑ x ∈ Finset.Icc 1 n, (Real.exp (-c)) ^ x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hrew]
    have hq_pos : 0 ≤ Real.exp (-c) := le_of_lt (Real.exp_pos _)
    have hq_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 := geom_sum_Icc_le (Real.exp (-c)) hq_pos hq_lt n
    have h2 : Real.exp (-c) / (1 - Real.exp (-c)) ≤ 1 / c := by
      have hexp : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
      have hpos1 : 0 < 1 - Real.exp (-c) := by linarith
      rw [div_le_div_iff₀ hpos1 hc_pos]
      have hmul : Real.exp (-c) * Real.exp c = 1 := by
        rw [← Real.exp_add]
        simp
      nlinarith [Real.exp_pos (-c)]
    exact le_trans h1 h2
  have hcomb : (P.card : ℝ) * Real.exp (-c * (n : ℝ)) ≤ Real.exp (1 / c) := by
    calc
      (P.card : ℝ) * Real.exp (-c * (n : ℝ))
          = ∑ S ∈ P, ∏ x ∈ S, Real.exp (-c * (x : ℝ)) := hsum_P
      _ ≤ ∏ x ∈ Finset.Icc 1 n, (1 + Real.exp (-c * (x : ℝ))) := by
          rw [← hprod_eq]
          exact hle_powerset
      _ ≤ Real.exp (∑ x ∈ Finset.Icc 1 n, Real.exp (-c * (x : ℝ))) := hprod_le
      _ ≤ Real.exp (1 / c) := Real.exp_le_exp.mpr hgeom
  have hcn : c * (n : ℝ) + 1 / c = 2 * Real.sqrt (n : ℝ) := by
    dsimp [c]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    field_simp
    linarith
  have hfinal : (P.card : ℝ) ≤ Real.exp (c * (n : ℝ) + 1 / c) := by
    rw [Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos (c * (n : ℝ))))
    have h2 : Real.exp (-c * (n : ℝ)) * Real.exp (c * (n : ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (P.card : ℝ) = (P.card : ℝ) * Real.exp (-c * (n : ℝ)) * Real.exp (c * (n : ℝ)) := by
        rw [mul_assoc, h2, mul_one]
      _ ≤ Real.exp (1 / c) * Real.exp (c * (n : ℝ)) := h1
      _ = Real.exp (c * (n : ℝ)) * Real.exp (1 / c) := mul_comm _ _
  rwa [hcn] at hfinal

private lemma upper_bound (n : ℕ) (hn : 20 ≤ n) :
    Real.log (OMA.S_oeis_a265840.a n : ℝ) ≤
      3 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) + 2 * Real.sqrt (n : ℝ) := by
  set P := (Finset.Icc 1 n).powerset.filter (fun S : Finset ℕ => S.sum id = n)
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a265840.a n : ℝ) := (lower_bound n (by omega)).2
  have ha_le : (OMA.S_oeis_a265840.a n : ℝ) ≤
      (P.card : ℝ) * Real.exp (3 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ))) := by
    unfold OMA.S_oeis_a265840.a
    change ((∑ S ∈ P, S.prod (fun k : ℕ => k ^ 3) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sum]
    calc
      ∑ S ∈ P, ((S.prod (fun k : ℕ => k ^ 3) : ℕ) : ℝ)
          ≤ ∑ _S ∈ P, Real.exp (3 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ))) :=
        Finset.sum_le_sum (fun S hS => term_upper_bound n hn S hS)
      _ = (P.card : ℝ) * Real.exp (3 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_partitions_le n (by omega)
  have ha_le_exp : (OMA.S_oeis_a265840.a n : ℝ) ≤
      Real.exp (3 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) + 2 * Real.sqrt (n : ℝ)) := by
    rw [Real.exp_add, mul_comm]
    exact le_trans ha_le (mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _)))
  have hlog := Real.log_le_log ha_pos ha_le_exp
  rwa [Real.log_exp] at hlog

private lemma g_pos (n : ℕ) (hn : 20 ≤ n) : 0 < g n := by
  unfold g
  have hn_r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hlog : 2 < Real.log (2 * (n : ℝ)) := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h3 := exp_one_le_three
    have hlt : Real.log (Real.exp 2) < Real.log (2 * (n : ℝ)) :=
      Real.log_lt_log (Real.exp_pos 2) (by nlinarith [Real.exp_pos 1])
    rwa [Real.log_exp] at hlt
  nlinarith

private lemma tendsto_sqrt_two_mul :
    Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)

private lemma tendsto_log_two_mul :
    Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)

private lemma tendsto_lower_ratio :
    Tendsto (fun n : ℕ =>
      (3 * (Real.sqrt (2 * (n : ℝ)) - 2) * (Real.log (Real.sqrt (2 * (n : ℝ)) - 2) - 1)) / g n)
      atTop (nhds 1) := by
  have h_inv : Tendsto (fun n : ℕ => 2 / Real.sqrt (2 * (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_two_mul
  have h_one_sub : Tendsto (fun n : ℕ => 1 - 2 / Real.sqrt (2 * (n : ℝ))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h_inv
  have h_log_one_sub :
      Tendsto (fun n : ℕ => Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ)))) atTop (nhds 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h_one_sub
    simpa [Function.comp_def, Real.log_one] using h
  have h_log_sub2 : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) - 2) atTop atTop :=
    tendsto_log_two_mul.atTop_add tendsto_const_nhds
  have h_err :
      Tendsto (fun n : ℕ => 2 * Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) /
        (Real.log (2 * (n : ℝ)) - 2)) atTop (nhds 0) := by
    have hnum : Tendsto (fun n : ℕ => 2 * Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ)))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul h_log_one_sub
    exact hnum.div_atTop h_log_sub2
  have h_second :
      Tendsto (fun n : ℕ => 1 + 2 * Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) /
        (Real.log (2 * (n : ℝ)) - 2)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add h_err
  have h_prod :
      Tendsto (fun n : ℕ => (1 - 2 / Real.sqrt (2 * (n : ℝ))) *
        (1 + 2 * Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) /
          (Real.log (2 * (n : ℝ)) - 2))) atTop (nhds 1) := by
    simpa using h_one_sub.mul h_second
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 20] with n hn
  have hn_r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hs_gt2 : 2 < Real.sqrt (2 * (n : ℝ)) := by
    have hlt : Real.sqrt 4 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    rwa [show Real.sqrt 4 = 2 by norm_num] at hlt
  have hlog_gt2 : 0 < Real.log (2 * (n : ℝ)) - 2 := by
    have h1 := g_pos n hn
    unfold g at h1
    have h2 : 0 < 3 * Real.sqrt ((n : ℝ) / 2) := by positivity
    nlinarith
  have hg_eq : g n = (3 / 2) * Real.sqrt (2 * (n : ℝ)) * (Real.log (2 * (n : ℝ)) - 2) := by
    have hsq : 2 * Real.sqrt ((n : ℝ) / 2) = Real.sqrt (2 * (n : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    calc
      g n = (3 / 2) * (2 * Real.sqrt ((n : ℝ) / 2)) * (Real.log (2 * (n : ℝ)) - 2) := by
        unfold g
        ring
      _ = (3 / 2) * Real.sqrt (2 * (n : ℝ)) * (Real.log (2 * (n : ℝ)) - 2) := by rw [hsq]
  have hfactor : Real.sqrt (2 * (n : ℝ)) - 2 =
      Real.sqrt (2 * (n : ℝ)) * (1 - 2 / Real.sqrt (2 * (n : ℝ))) := by
    field_simp
  have hlog_split : Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) =
      Real.log (Real.sqrt (2 * (n : ℝ)) - 2) - Real.log (2 * (n : ℝ)) / 2 := by
    have h1 : Real.log (Real.sqrt (2 * (n : ℝ)) - 2) =
        Real.log (Real.sqrt (2 * (n : ℝ))) + Real.log (1 - 2 / Real.sqrt (2 * (n : ℝ))) := by
      rw [hfactor, Real.log_mul (ne_of_gt hs_pos) (by
        have : 0 < 1 - 2 / Real.sqrt (2 * (n : ℝ)) := by
          rw [sub_pos, div_lt_one hs_pos]
          exact hs_gt2
        exact ne_of_gt this)]
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  rw [hg_eq, hlog_split]
  have hne1 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := ne_of_gt hs_pos
  have hne2 : Real.log (2 * (n : ℝ)) - 2 ≠ 0 := ne_of_gt hlog_gt2
  field_simp [hne1, hne2]
  ring

private lemma tendsto_upper_ratio :
    Tendsto (fun n : ℕ =>
      (3 * Real.sqrt ((n : ℝ) / 2) * Real.log (2 * (n : ℝ)) + 2 * Real.sqrt (n : ℝ)) / g n)
      atTop (nhds 1) := by
  have h_log_sub2 : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) - 2) atTop atTop :=
    tendsto_log_two_mul.atTop_add tendsto_const_nhds
  have h_err :
      Tendsto (fun n : ℕ => (2 + 2 * Real.sqrt 2 / 3) / (Real.log (2 * (n : ℝ)) - 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h_log_sub2
  have h_one_add :
      Tendsto (fun n : ℕ => 1 + (2 + 2 * Real.sqrt 2 / 3) / (Real.log (2 * (n : ℝ)) - 2))
        atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add h_err
  refine h_one_add.congr' ?_
  filter_upwards [eventually_ge_atTop 20] with n hn
  have hn_r : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hlog_gt2 : 0 < Real.log (2 * (n : ℝ)) - 2 := by
    have h1 := g_pos n hn
    unfold g at h1
    have h2 : 0 < 3 * Real.sqrt ((n : ℝ) / 2) := by positivity
    nlinarith
  have hsqrt_rel : 2 * Real.sqrt (n : ℝ) = (2 * Real.sqrt 2 / 3) * (3 * Real.sqrt ((n : ℝ) / 2)) := by
    have h1 : Real.sqrt 2 * Real.sqrt ((n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    linarith
  unfold g
  rw [hsqrt_rel]
  have hne1 : Real.sqrt ((n : ℝ) / 2) ≠ 0 := ne_of_gt hsq_pos
  have hne2 : Real.log (2 * (n : ℝ)) - 2 ≠ 0 := ne_of_gt hlog_gt2
  field_simp [hne1, hne2]
  ring

end OMA.P_oeis_a265840

theorem OMA.solution : type_of% @OMA.S_oeis_a265840.main := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    OMA.P_oeis_a265840.tendsto_lower_ratio
    OMA.P_oeis_a265840.tendsto_upper_ratio ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    exact div_le_div_of_nonneg_right
      (OMA.P_oeis_a265840.lower_bound n (by omega)).1
      (le_of_lt (OMA.P_oeis_a265840.g_pos n hn))
  · filter_upwards [Filter.eventually_ge_atTop 20] with n hn
    exact div_le_div_of_nonneg_right
      (OMA.P_oeis_a265840.upper_bound n hn)
      (le_of_lt (OMA.P_oeis_a265840.g_pos n hn))
