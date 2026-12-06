import OMAStatements.S_mo_482430
import Mathlib

open Real

lemma fact_upper (m : ℕ) : (((m+1).factorial : ℕ) : ℝ) ≤
    exp 1 * ((m+1 : ℕ) : ℝ) * (((m+1 : ℕ) : ℝ) / exp 1)^(m+1) := by
  have h : Stirling.stirlingSeq (m+1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  have h2 : √((m+1 : ℕ) : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact le_self_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) two_ne_zero
  have h3 : √(2:ℝ) ≠ 0 := by positivity
  refine h.trans (le_trans (b := exp 1 * √((m+1 : ℕ) : ℝ) * (((m+1 : ℕ) : ℝ) / exp 1)^(m+1))
    (le_of_eq ?_) ?_)
  · rw [div_mul_eq_mul_div, div_eq_iff h3]
    ring
  · gcongr

lemma key_bound (r : ℕ) (L : ℝ) (hr : 99 ≤ (r:ℝ)) (hL : 1 ≤ L) (h1 : (r:ℝ) ≤ exp 1 ^ 2 * L) :
    exp 1 * exp 1 ^ r * L * (((r+1).factorial : ℝ) * (r.factorial : ℝ)) ≤
      1024 * exp 1 ^ 4 * (((r+1)*r).choose (r+8) : ℝ) * L^(r+8) := by
  have hx : (0:ℝ) < r := by linarith
  have hr' : 99 ≤ r := by exact_mod_cast hr
  have hF : (r.factorial : ℝ) ≤ exp 1 * r * ((r:ℝ) / exp 1)^r := by
    obtain ⟨m, hm⟩ : ∃ m, r = m+1 := ⟨r-1, by omega⟩
    rw [hm]
    exact fact_upper m
  have had : (r:ℝ)^r = ((r:ℝ) / exp 1)^r * exp 1 ^ r := by
    rw [← mul_pow]
    congr 1
    field_simp
  have ha : ((r:ℝ) / exp 1)^r * exp 1 ^ r ≤ (exp 1 ^ r)^2 * L^r := by
    rw [← had, pow_right_comm (exp 1) r 2, ← mul_pow]
    exact pow_le_pow_left₀ hx.le h1 r
  have h8 : (r+8).factorial ≤ r.factorial * (r+8)^8 := by
    have h := Nat.factorial_mul_descFactorial (show 8 ≤ r+8 by omega)
    rw [Nat.add_sub_cancel] at h
    rw [← h]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have h8' : ((r+8).factorial : ℝ) ≤ (r.factorial : ℝ) * (256 * (r:ℝ)^8) := by
    have : ((r+8).factorial : ℝ) ≤ (r.factorial : ℝ) * ((r:ℝ)+8)^8 := by exact_mod_cast h8
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ((r:ℝ)+8)^8 ≤ (2*(r:ℝ))^8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      _ = 256 * (r:ℝ)^8 := by ring
  have e1 : (((r+1)*r + 1 - (r+8) : ℕ) : ℝ) = (r:ℝ)^2 - 7 := by
    rw [Nat.cast_sub (by nlinarith)]
    push_cast
    ring
  have hC : ((r:ℝ)^2 - 7)^(r+8) / ((r+8).factorial : ℝ) ≤ (((r+1)*r).choose (r+8) : ℝ) := by
    have h := (Nat.pow_le_choose _ _ : (((r+1)*r + 1 - (r+8) : ℕ) : ℝ)^(r+8) /
      ((r+8).factorial : ℝ) ≤ (((r+1)*r).choose (r+8) : ℝ))
    rwa [e1] at h
  have hb : ((r:ℝ)^2)^(r+8) / 2 ≤ ((r:ℝ)^2 - 7)^(r+8) := by
    have h7 : (r:ℝ)^2 - 7 = (r:ℝ)^2 * (1 + -(7/(r:ℝ)^2)) := by
      field_simp
      try ring
    have h72 : 7/(r:ℝ)^2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hq : ((r:ℝ)+8) * (7/(r:ℝ)^2) ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hr hx.le]
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(7/(r:ℝ)^2) by linarith) (r+8)
    push_cast at h
    rw [h7, mul_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hC' : ((r:ℝ)^r)^2 * (r:ℝ)^8 ≤ 512 * (r.factorial : ℝ) * (((r+1)*r).choose (r+8) : ℝ) := by
    have h2 := (div_le_iff₀ (by positivity)).1 hC
    have e : ((r:ℝ)^2)^(r+8) = ((r:ℝ)^r)^2 * (r:ℝ)^8 * (r:ℝ)^8 := by
      rw [pow_add, pow_right_comm (r:ℝ) 2 r]
      ring
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < (r:ℝ)^8 by positivity)
    calc ((r:ℝ)^r)^2 * (r:ℝ)^8 * (r:ℝ)^8 = ((r:ℝ)^2)^(r+8) := e.symm
      _ ≤ 2 * ((r:ℝ)^2 - 7)^(r+8) := by linarith
      _ ≤ 2 * ((((r+1)*r).choose (r+8) : ℝ) * ((r+8).factorial : ℝ)) := by linarith
      _ ≤ 2 * ((((r+1)*r).choose (r+8) : ℝ) * ((r.factorial : ℝ) * (256 * (r:ℝ)^8))) := by gcongr
      _ = _ := by ring
  rw [had] at hC'
  obtain ⟨d, hd⟩ : ∃ d, d = ((r:ℝ) / exp 1)^r := ⟨_, rfl⟩
  rw [← hd] at hF ha hC'
  have hd0 : 0 ≤ d := by
    rw [hd]
    positivity
  have hL0 : 0 ≤ L := by linarith
  have hL8 : L ≤ L^8 * (r:ℝ)^4 :=
    calc L ≤ L^8 := le_self_pow₀ hL (by norm_num)
      _ ≤ L^8 * (r:ℝ)^4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have hs : ((r+1).factorial : ℝ) ≤ 2 * r * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < (r.factorial : ℝ) by positivity)
  rw [pow_add L]
  calc exp 1 * exp 1 ^ r * L * (((r+1).factorial : ℝ) * (r.factorial : ℝ)) * (r.factorial : ℝ)
      ≤ exp 1 * exp 1 ^ r * L * ((2 * r * (r.factorial : ℝ)) * (r.factorial : ℝ))
          * (r.factorial : ℝ) := by gcongr
    _ = 2 * exp 1 * exp 1 ^ r * L * r * (r.factorial : ℝ)^3 := by ring
    _ ≤ 2 * exp 1 * exp 1 ^ r * L * r * (exp 1 * r * d)^3 := by gcongr
    _ = 2 * exp 1 ^ 4 * (r:ℝ)^4 * d^2 * (L * (d * exp 1 ^ r)) := by ring
    _ ≤ 2 * exp 1 ^ 4 * (r:ℝ)^4 * d^2 * (L^8 * (r:ℝ)^4 * ((exp 1 ^ r)^2 * L^r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hL8 ha (by positivity) (by positivity))
        (by positivity)
    _ = 2 * exp 1 ^ 4 * ((d * exp 1 ^ r)^2 * (r:ℝ)^8) * (L^r * L^8) := by ring
    _ ≤ 2 * exp 1 ^ 4 * (512 * (r.factorial : ℝ) * (((r+1)*r).choose (r+8) : ℝ))
          * (L^r * L^8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' (by positivity)) (by positivity)
    _ = _ := by ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482430.main) := by
  intro h
  obtain ⟨K, hK⟩ := h.bound
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).def
      (show (0:ℝ) < 1/(exp 2 + 1) by positivity))
  obtain ⟨n, hn, hL, hL', hp, hn1⟩ := (hK.and ((hlog.eventually_ge_atTop 100).and
    ((hlog.eventually_gt_atTop (K * (1024 * exp 1 ^ 4))).and
      (hpow.and (Filter.eventually_ge_atTop 1))))).exists
  have hL1 : (100:ℝ) ≤ Real.log n := hL
  have hL2 : K * (1024 * exp 1 ^ 4) < Real.log n := hL'
  have hp' : ‖Real.log n ^ 3‖ ≤ 1/(exp 2 + 1) * ‖(n:ℝ)‖ := hp
  have hN0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hL0 : 0 < Real.log n := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hN0.le, one_div,
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at hp'
  obtain ⟨r, hr⟩ : ∃ r, r = ⌊exp 2 * Real.log n⌋₊ := ⟨_, rfl⟩
  have hr1 : (r:ℝ) ≤ exp 2 * Real.log n := by
    rw [hr]
    exact Nat.floor_le (mul_nonneg (exp_pos _).le hL0.le)
  have hr2 : exp 2 * Real.log n < r + 1 := by
    rw [hr]
    exact Nat.lt_floor_add_one _
  have he : (3:ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have h300 : (3:ℝ) * 100 ≤ exp 2 * Real.log n := mul_le_mul he hL1 (by norm_num) (exp_pos _).le
  have hr99 : (99:ℝ) ≤ r := by linarith
  have hcut : ((r+1 : ℕ) : ℝ) < OMA.S_mo_482430.cutoff n := by
    have hlg : 1 ≤ Real.log ((Real.log n)^2) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      nlinarith [Real.exp_one_lt_d9]
    unfold OMA.S_mo_482430.cutoff
    rw [lt_div_iff₀ (by positivity)]
    have h1 : ((r:ℝ)+1) * (Real.log n)^2 ≤ (Real.log n)^3 * (exp 2 + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right
        (show (r:ℝ)+1 ≤ Real.log n * (exp 2 + 1) by nlinarith) (sq_nonneg (Real.log n))]
    have h2 := mul_le_mul_of_nonneg_left hlg (show (0:ℝ) ≤ 8 * n by positivity)
    push_cast
    linarith
  have hterm : (n:ℝ)^(r+1+r) / (((r+1).factorial : ℝ) * (r.factorial : ℝ)) *
      ((((r+1)*r).choose (r+8) : ℝ) * (Real.log n / n)^(r+8)) / (n:ℝ)^(r+1)
        ≤ OMA.S_mo_482430.total n := by
    unfold OMA.S_mo_482430.total
    have hm : r+1 < ⌈OMA.S_mo_482430.cutoff n⌉₊ := Nat.lt_ceil.2 hcut
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => ?_)
      (Finset.mem_range.2 (show r < ⌈OMA.S_mo_482430.cutoff n⌉₊ by omega)))
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_)
      (Finset.mem_Ico.2 ⟨le_rfl, hm⟩))
    · try dsimp only
      gcongr
      exact Finset.single_le_sum
        (f := fun s => (((r+1)*r).choose s : ℝ) * (Real.log n / n)^s)
        (fun s _ => by positivity) (Finset.mem_Icc.2 ⟨le_rfl, by
          have : 99 ≤ r := by exact_mod_cast hr99
          nlinarith⟩)
    all_goals
      try dsimp only
      positivity
  have heq : (n:ℝ)^(r+1+r) / (((r+1).factorial : ℝ) * (r.factorial : ℝ)) *
      ((((r+1)*r).choose (r+8) : ℝ) * (Real.log n / n)^(r+8)) / (n:ℝ)^(r+1)
      = (((r+1)*r).choose (r+8) : ℝ) * (Real.log n)^(r+8) /
        (((r+1).factorial : ℝ) * (r.factorial : ℝ)) / (n:ℝ)^8 := by
    rw [div_pow]
    simp only [pow_add]
    field_simp
    try ring
  rw [heq] at hterm
  have hE2 : exp 2 = exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hG : (n:ℝ)^(exp 2) ≤ exp 1 * exp 1 ^ r := by
    have hb : exp 1 ^ r = exp r := by rw [← Real.exp_nat_mul, mul_one]
    rw [Real.rpow_def_of_pos hN0, hb, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [mul_comm]; linarith)
  have h1 : (n:ℝ)^(exp 2) * Real.log n ≤ (1024 * exp 1 ^ 4) *
      ((((r+1)*r).choose (r+8) : ℝ) * (Real.log n)^(r+8) /
        (((r+1).factorial : ℝ) * (r.factorial : ℝ))) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc (n:ℝ)^(exp 2) * Real.log n * (((r+1).factorial : ℝ) * (r.factorial : ℝ))
        ≤ exp 1 * exp 1 ^ r * Real.log n * (((r+1).factorial : ℝ) * (r.factorial : ℝ)) := by
          gcongr
      _ ≤ _ := key_bound r (Real.log n) hr99 (by linarith) (by rw [← hE2]; exact hr1)
      _ = _ := by ring
  have h8 : (n:ℝ)^(8:ℝ) = (n:ℝ)^8 := by exact_mod_cast Real.rpow_natCast (n:ℝ) 8
  have h2 : (n:ℝ)^(exp 2 - 8) * Real.log n ≤
      (1024 * exp 1 ^ 4) * OMA.S_mo_482430.total n := by
    rw [Real.rpow_sub hN0, h8, div_mul_eq_mul_div]
    refine le_trans (div_le_div_of_nonneg_right h1 (by positivity)) ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hterm (by positivity)
  have hg : 0 < (n:ℝ)^(exp 2 - 8) := Real.rpow_pos_of_pos hN0 _
  have h3 : OMA.S_mo_482430.total n ≤ K * ‖(n:ℝ)^(exp 2 - 8)‖ := (Real.le_norm_self _).trans hn
  rw [Real.norm_of_nonneg hg.le] at h3
  have h4 : (n:ℝ)^(exp 2 - 8) * Real.log n ≤
      (n:ℝ)^(exp 2 - 8) * ((1024 * exp 1 ^ 4) * K) :=
    calc _ ≤ (1024 * exp 1 ^ 4) * OMA.S_mo_482430.total n := h2
      _ ≤ (1024 * exp 1 ^ 4) * (K * (n:ℝ)^(exp 2 - 8)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 hg
  linarith
