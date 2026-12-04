import OMAStatements.S_mo_415141

namespace OMA.X_mo_415141
open PowerSeries Filter Finset OMA.S_mo_415141

private noncomputable abbrev q (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

private theorem term_def (n k : ℕ) :
    term n k = (n.choose k : ℝ) * q k ^ k * (1 - q k) ^ (n-k) := rfl

private theorem summand_coeff (n k : ℕ) (hk : k ≤ n) :
    coeff n (summand k) = term n k := by
  rw [summand, coeff_C_mul, coeff_X_pow_mul', if_pos hk, coeff_rescale,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, term_def]
  rw [Nat.add_sub_of_le hk]
  ring

private theorem coeff_sum (n : ℕ) :
    coefficient n = ∑ k ∈ Ico 1 (n+1), term n k := by
  have h : Ico 1 (n+1) = Icc 1 n := by ext k; simp
  rw [coefficient, h]
  exact sum_congr rfl fun k hk => summand_coeff n k (mem_Icc.mp hk).2

private theorem q_pos (k : ℕ) : 0 < q k := by positivity

private theorem q_succ (k : ℕ) : q (k+1) = q k / 2 := by
  simp [q, pow_succ, div_eq_mul_inv]

private theorem q_eq_inv (k : ℕ) : q k = ((2 : ℝ)^k)⁻¹ := inv_pow _ _

private theorem q_bound {j k : ℕ} (h : j ≤ k) : q k ≤ q j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem q_half {k : ℕ} (hk : 1 ≤ k) : q k ≤ 1/2 := by
  exact (q_bound hk).trans_eq (by norm_num)

private theorem term_pos {n k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ n) : 0 < term n k := by
  rw [term_def]
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos h₂
  have hq := q_pos k
  have hx : 0 < 1 - q k := by linarith [q_half h₁]
  exact mul_pos (mul_pos hc (pow_pos hq _)) (pow_pos hx _)

private theorem cutoff_lower (n : ℕ) : cutoff n * 2 ^ cutoff n ≤ n := by
  exact Nat.findGreatest_spec (P := fun k => k * 2^k ≤ n) (Nat.zero_le _) (by simp)

private theorem cutoff_ge {n k : ℕ} (h : k * 2^k ≤ n) : k ≤ cutoff n := by
  exact Nat.le_findGreatest (P := fun k => k * 2^k ≤ n)
    ((Nat.le_mul_of_pos_right k (by positivity)).trans h) h

private theorem cutoff_tends : Tendsto cutoff atTop atTop :=
  tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k * 2^k, fun _ hn => cutoff_ge hn⟩

private theorem cutoff_room {n t : ℕ} (ht : 2 ≤ t) (hn : t * 2^t ≤ n) :
    4*t ≤ n := by
  have hp : 4 ≤ (2 : ℕ)^t := by
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ht
  nlinarith only [hn, Nat.mul_le_mul_left t hp]

private theorem cutoff_upper (n : ℕ) :
    n < (cutoff n + 1) * 2 ^ (cutoff n + 1) := by
  by_contra! hn
  exact (Nat.not_succ_le_self _) (cutoff_ge hn)

private theorem choose_rel (n k : ℕ) (h : k ≤ n) :
    (n.choose (k+1) : ℝ) * (k+1) = (n.choose k : ℝ) * ((n : ℝ)-k) := by
  exact_mod_cast Nat.choose_succ_right_eq n k

private theorem left_ratio {n k : ℕ} (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    term n k = term n (k+1) *
      (((2 : ℝ)^k * (k+1)) / (((n : ℝ)-k) * q (k+1))) *
      (1 - 2*q (k+1)) *
      (((1 - 2*q (k+1)) / (1 - q (k+1))) ^ (n-(k+1))) := by
  let u := q (k+1)
  have hu : 0 < u := q_pos _
  have hv : (1 : ℝ) - u ≠ 0 := by
    have := q_half (k := k+1) (by omega)
    dsimp [u]
    linarith
  have hkq : q k = 2*u := by dsimp [u]; rw [q_succ]; ring
  have hsub : n-k = n-(k+1)+1 := by omega
  have hd : (n : ℝ) - k ≠ 0 := by
    have : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
    linarith
  have hchoose : (n.choose k : ℝ) = (n.choose (k+1) : ℝ) * (k+1) / ((n : ℝ)-k) :=
    (eq_div_iff hd).mpr (choose_rel n k (by omega)).symm
  change (n.choose k : ℝ) * q k ^ k * (1-q k) ^ (n-k) =
    (n.choose (k+1) : ℝ) * u ^ (k+1) * (1-u) ^ (n-(k+1)) *
      (((2 : ℝ)^k * (k+1)) / (((n : ℝ)-k) * u)) * (1-2*u) *
      (((1-2*u) / (1-u)) ^ (n-(k+1)))
  rw [hkq, hchoose, hsub, pow_succ (1-2*u), pow_succ u, mul_pow, div_pow]
  field_simp [hu.ne', hv, hd, pow_ne_zero _ hv]

private theorem right_ratio {n k : ℕ} (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    term n (k+1) = term n k *
      (((n : ℝ)-k) * q k / (k+1)) *
      q (k+1) *
      (1-q k)⁻¹ *
      (((1 - q k/2) / (1 - q k)) ^ (n-(k+1))) := by
  let u := q k
  have hv : (1 : ℝ) - u ≠ 0 := by
    have := q_half hk
    dsimp [u]
    linarith
  have hsub : n-k = n-(k+1)+1 := by omega
  have hd : (k : ℝ) + 1 ≠ 0 := by positivity
  have hchoose : (n.choose (k+1) : ℝ) = (n.choose k : ℝ) * ((n : ℝ)-k) / (k+1) :=
    (eq_div_iff hd).mpr (choose_rel n k (by omega))
  have hpow : q (k+1) ^ (k+1) = u ^ k * u * q (k+1) := by
    change (u * (2 : ℝ)⁻¹) ^ (k+1) = u ^ k * u * ((2 : ℝ)⁻¹ ^ (k+1))
    rw [mul_pow, pow_succ u]
  change (n.choose (k+1) : ℝ) * q (k+1) ^ (k+1) * (1-q (k+1)) ^ (n-(k+1)) =
    (n.choose k : ℝ) * u ^ k * (1-u) ^ (n-k) *
      (((n : ℝ)-k) * u / (k+1)) * q (k+1) * (1-u)⁻¹ *
      (((1-u/2) / (1-u)) ^ (n-(k+1)))
  rw [hchoose, hpow, hsub, pow_succ (1-u), q_succ k, div_pow]
  field_simp [hv, hd, pow_ne_zero _ hv]
  ring

private noncomputable def rateL (t : ℕ) : ℝ :=
  Real.exp 1 * (2 * Real.exp (-1))^t

private noncomputable def rateR (t : ℕ) : ℝ :=
  (Real.exp (4/7) / 2)^(t+1)

private theorem rateL_eq (t : ℕ) :
    rateL t = (2 : ℝ)^t * Real.exp (1-(t : ℝ)) := by
  unfold rateL
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_left_comm (2^t), ← Real.exp_add]
  congr 2
  ring

private theorem rateR_eq (t : ℕ) :
    rateR t = q (t+1) * Real.exp ((4/7 : ℝ) * ((t : ℝ)+1)) := by
  unfold rateR
  rw [div_eq_mul_inv, mul_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

private theorem cast_peak_lower {n t : ℕ} (h : t*2^t ≤ n) : (t : ℝ) ≤ n * q t := by
  rw [q_eq_inv, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^t)).mpr
  exact_mod_cast h

private theorem cast_peak_upper {n t : ℕ} (h : n < (t+1)*2^(t+1)) :
    (n : ℝ) * q (t+1) ≤ (t : ℝ)+1 := by
  rw [q_eq_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(t+1))).mpr
  exact_mod_cast h.le

private theorem left_step {n t k : ℕ} (ht : 2 ≤ t) (hn : t*2^t ≤ n)
    (hk : 1 ≤ k) (hkt : k+1 ≤ t) : term n k ≤ rateL t * term n (k+1) := by
  have h4 := cutoff_room ht hn
  have hkn : k+1 ≤ n := by omega
  let u := q (k+1)
  have hu : 0 < u := q_pos _
  have huh : u ≤ 1/2 := q_half (by omega)
  have hu1 : 0 < 1-u := by linarith
  have hu2 : 0 ≤ 1-2*u := by linarith
  have hterm : 0 ≤ term n (k+1) := (term_pos (by omega) hkn).le
  have hnk : 0 < (n : ℝ)-k := by
    exact sub_pos.mpr (by exact_mod_cast (show k < n by omega))
  have hnu : (t : ℝ) ≤ n * u := (cast_peak_lower hn).trans
    (mul_le_mul_of_nonneg_left (q_bound hkt) (Nat.cast_nonneg _))
  have hku : ((k+1 : ℕ) : ℝ) * u ≤ 1 := by
    change ((k+1 : ℕ) : ℝ) * q (k+1) ≤ 1
    rw [q_eq_inv, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(k+1))).mpr
    rw [one_mul]
    exact_mod_cast (k+1).lt_two_pow_self.le
  have h2k : (n : ℝ) ≤ 2 * ((n : ℝ)-k) := by
    have he : 2*k ≤ n := by omega
    have he' : 2 * (k : ℝ) ≤ n := by exact_mod_cast he
    linarith
  have hfr : ((2 : ℝ)^k * (k+1)) / (((n : ℝ)-k)*u) ≤ (2:ℝ)^t := by
    calc
      _ ≤ (2:ℝ)^(k+1) := by
        apply (div_le_iff₀ (mul_pos hnk hu)).mpr
        rw [pow_succ, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hkc : (k : ℝ)+1 ≤ t := by exact_mod_cast hkt
        exact (hkc.trans hnu).trans (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2k hu.le)
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hkt
  have hrat : (1-2*u)/(1-u) ≤ Real.exp (-u) := by
    calc
      _ ≤ 1-u := (div_le_iff₀ hu1).mpr (by nlinarith [sq_nonneg u])
      _ ≤ _ := by linarith only [Real.add_one_le_exp (-u)]
  have hexp : ((1-2*u)/(1-u))^(n-(k+1)) ≤ Real.exp (1-(t : ℝ)) := by
    calc
      _ ≤ (Real.exp (-u))^(n-(k+1)) := pow_le_pow_left₀ (div_nonneg hu2 hu1.le) hrat _
      _ = Real.exp (((n-(k+1) : ℕ) : ℝ) * (-u)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub hkn]
        nlinarith only [hnu, hku]
  rw [left_ratio hk hkn, rateL_eq]
  change term n (k+1) * (((2 : ℝ)^k * (k+1)) / (((n : ℝ)-k)*u)) *
      (1-2*u) * (((1-2*u)/(1-u))^(n-(k+1))) ≤ _
  have hnonneg : 0 ≤ ((2 : ℝ)^k * (k+1)) / (((n : ℝ)-k)*u) := by positivity
  calc
    _ ≤ term n (k+1) * (2 : ℝ)^t * 1 * Real.exp (1-(t : ℝ)) := by
      gcongr
      linarith
    _ = _ := by ring

private theorem right_step {n t k : ℕ} (ht : 2 ≤ t) (hn : n < (t+1)*2^(t+1))
    (hkt : t+1 ≤ k) (hkn : k+1 ≤ n) : term n (k+1) ≤ rateR t * term n k := by
  have hk : 1 ≤ k := by omega
  let u := q k
  have hu : 0 < u := q_pos _
  have huh : u ≤ 1/8 := (q_bound (show 3 ≤ k by omega)).trans_eq (by norm_num)
  have hu1 : 0 < 1-u := by linarith
  have hu2 : 0 ≤ 1-u/2 := by linarith
  have hterm : 0 ≤ term n k := (term_pos hk (by omega)).le
  have hnk : 0 ≤ (n : ℝ)-k := by exact sub_nonneg.mpr (by exact_mod_cast (show k ≤ n by omega))
  have hnu : (n : ℝ)*u ≤ (t : ℝ)+1 := (mul_le_mul_of_nonneg_left
    (q_bound hkt) (Nat.cast_nonneg _)).trans (cast_peak_upper hn)
  have hf : ((n : ℝ)-k)*u / ((k : ℝ)+1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ)+1)).mpr
    have ht' : (t : ℝ)+1 ≤ k := by exact_mod_cast hkt
    have hku : 0 ≤ (k : ℝ)*u := by positivity
    nlinarith only [hnu, ht', hku]
  have hrat : (1-u/2)/(1-u) ≤ Real.exp (4/7*u) := by
    calc
      _ ≤ 1+4/7*u := by
        apply (div_le_iff₀ hu1).mpr
        have hx : 0 ≤ u*(1/8-u) := mul_nonneg hu.le (by linarith)
        nlinarith only [hx]
      _ ≤ _ := by linarith only [Real.add_one_le_exp (4/7*u)]
  have hexp : ((1-u/2)/(1-u))^(n-(k+1)) ≤ Real.exp ((4/7)*((t : ℝ)+1)) := by
    calc
      _ ≤ (Real.exp (4/7*u))^(n-(k+1)) := pow_le_pow_left₀ (div_nonneg hu2 hu1.le) hrat _
      _ = Real.exp (((n-(k+1) : ℕ) : ℝ)*(4/7*u)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub hkn]
        have hku : 0 ≤ ((k+1 : ℕ) : ℝ)*u := by positivity
        nlinarith only [hnu, hku]
  have hinv : (1-u)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ hu1).mpr
    linarith
  have hq : q (k+1) ≤ q (t+2) := q_bound (by omega)
  rw [right_ratio hk hkn, rateR_eq]
  change term n k * (((n : ℝ)-k)*u / ((k : ℝ)+1)) * q (k+1) *
    (1-u)⁻¹ * (((1-u/2)/(1-u))^(n-(k+1))) ≤ _
  have hfr : 0 ≤ ((n : ℝ)-k)*u / ((k : ℝ)+1) := by positivity
  calc
    _ ≤ term n k * 1 * q (t+2) * 2 * Real.exp ((4/7)*((t : ℝ)+1)) := by gcongr
    _ = _ := by rw [show t+2 = (t+1)+1 by omega, q_succ]; ring

private theorem sum_left_tail (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hnn : ∀ k ∈ Ico a (b+1), 0 ≤ f k)
    (hstep : ∀ k ∈ Ico a b, f k ≤ r * f (k+1)) :
    (∑ k ∈ Ico a b, f k) ≤ 2*r*f b := by
  let s := ∑ k ∈ Ico a b, f k
  have hs : 0 ≤ s := sum_nonneg fun k hk =>
    hnn k (mem_Ico.mpr ⟨(mem_Ico.mp hk).1, by have := (mem_Ico.mp hk).2; omega⟩)
  have h : s ≤ r*(s+f b) := calc
    _ ≤ ∑ k ∈ Ico a b, r * f (k+1) := sum_le_sum hstep
    _ = r * ∑ k ∈ Ico (a+1) (b+1), f k := by
      rw [mul_sum]
      exact sum_Ico_add' (fun k => r * f k) a b 1
    _ ≤ r * ∑ k ∈ Ico a (b+1), f k := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => hnn k hk)
      intro k hk
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      exact mem_Ico.mpr ⟨by omega, h₂⟩
    _ = _ := by rw [sum_Ico_succ_top hab]
  change s ≤ _
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hr') hs]

private theorem sum_right_tail (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hnn : ∀ k ∈ Ico a (b+1), 0 ≤ f k)
    (hstep : ∀ k ∈ Ico a b, f (k+1) ≤ r * f k) :
    (∑ k ∈ Ico (a+1) (b+1), f k) ≤ 2*r*f a := by
  let s := ∑ k ∈ Ico (a+1) (b+1), f k
  have hs : 0 ≤ s := sum_nonneg fun k hk =>
    hnn k (mem_Ico.mpr ⟨by have := (mem_Ico.mp hk).1; omega, (mem_Ico.mp hk).2⟩)
  have h : s ≤ r*(f a+s) := calc
    _ = ∑ k ∈ Ico a b, f (k+1) := (sum_Ico_add' f a b 1).symm
    _ ≤ ∑ k ∈ Ico a b, r * f k := sum_le_sum hstep
    _ = r * ∑ k ∈ Ico a b, f k := by rw [mul_sum]
    _ ≤ r * ∑ k ∈ Ico a (b+1), f k := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => hnn k hk)
      intro k hk
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      exact mem_Ico.mpr ⟨h₁, by omega⟩
    _ = _ := by rw [sum_eq_sum_Ico_succ_bot (by omega : a < b+1)]
  change s ≤ _
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hr') hs]

private noncomputable def errorRate (t : ℕ) : ℝ := rateL t + rateR t

private theorem errorRate_nonneg (t : ℕ) : 0 ≤ errorRate t := by
  unfold errorRate rateL rateR
  positivity

private theorem errorRate_tends : Tendsto errorRate atTop (nhds 0) := by
  have hl : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]
    exact Real.exp_one_gt_two
  have hr : Real.exp (4/7)/2 < 1 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr (by linarith only [Real.log_two_gt_d9])
  have hL : Tendsto rateL atTop (nhds 0) := by
    unfold rateL
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hl).const_mul (Real.exp 1)
  have hR : Tendsto rateR atTop (nhds 0) := by
    unfold rateR
    simpa [pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).mul_const (Real.exp (4/7)/2)
  unfold errorRate
  simpa using hL.add hR

private theorem peak_ratio {n : ℕ} (ht : 2 ≤ cutoff n) (hr : errorRate (cutoff n) ≤ 1/2) :
    let t := cutoff n
    let x := coefficient n / (term n t + term n (t+1))
    1 ≤ x ∧ x ≤ 1+2*errorRate t := by
  let t := cutoff n
  let r := errorRate t
  have hlo : t*2^t ≤ n := cutoff_lower n
  have hhi : n < (t+1)*2^(t+1) := cutoff_upper n
  have hroom : 4*t ≤ n := cutoff_room ht hlo
  have htn : t+1 ≤ n := by omega
  have hL : rateL t ≤ r := by
    unfold r errorRate rateR
    have hp : 0 ≤ (Real.exp (4/7) / 2)^(t+1) := by positivity
    linarith
  have hR : rateR t ≤ r := by
    unfold r errorRate rateL
    have hp : 0 ≤ Real.exp 1 * (2 * Real.exp (-1))^t := by positivity
    linarith
  have hnon (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) : 0 ≤ term n k := (term_pos hk hn).le
  have hleft :=
    sum_left_tail (term n) (show 1 ≤ t by omega) (errorRate_nonneg t) hr
      (by
        intro k hk
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
        exact hnon k h₁ (by omega))
      (by
        intro k hk
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
        exact (left_step ht hlo h₁ (by omega)).trans
          (mul_le_mul_of_nonneg_right hL (hnon _ (by omega) (by omega))))
  have hright :=
    sum_right_tail (term n) htn (errorRate_nonneg t) hr
      (by
        intro k hk
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
        exact hnon k (by omega) (by omega))
      (by
        intro k hk
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
        exact (right_step ht hhi h₁ (by omega)).trans
          (mul_le_mul_of_nonneg_right hR (hnon _ (by omega) (by omega))))
  have hleft₀ : 0 ≤ ∑ k ∈ Ico 1 t, term n k := sum_nonneg fun k hk => by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    exact hnon k h₁ (by omega)
  have hright₀ : 0 ≤ ∑ k ∈ Ico (t+2) (n+1), term n k := sum_nonneg fun k hk => by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
    exact hnon k (by omega) (by omega)
  have he : coefficient n = (∑ k ∈ Ico 1 t, term n k) +
      (term n t + term n (t+1)) + ∑ k ∈ Ico (t+2) (n+1), term n k := by
    rw [coeff_sum, ← sum_Ico_consecutive (term n) (show 1 ≤ t+2 by omega) (show t+2 ≤ n+1 by omega),
      ← sum_Ico_consecutive (term n) (show 1 ≤ t by omega) (show t ≤ t+2 by omega),
      show t+2 = (t+1)+1 by omega, sum_Ico_succ_top (Nat.le_succ _),
      sum_Ico_succ_top (le_refl t), Ico_self, sum_empty, zero_add]
  have hpos : 0 < term n t + term n (t+1) :=
    add_pos (term_pos (by omega) (by omega)) (term_pos (by omega) htn)
  dsimp only
  change 1 ≤ coefficient n / (term n t + term n (t+1)) ∧
    coefficient n / (term n t + term n (t+1)) ≤ 1+2*r
  constructor
  · apply (le_div_iff₀ hpos).mpr
    rw [he]
    linarith
  · apply (div_le_iff₀ hpos).mpr
    rw [he]
    change (∑ k ∈ Ico 1 t, term n k) ≤ 2*r*term n t at hleft
    change (∑ k ∈ Ico (t+2) (n+1), term n k) ≤ 2*r*term n (t+1) at hright
    linarith

private theorem asymptotic :
    Tendsto (fun n => coefficient n / (term n (cutoff n) + term n (cutoff n + 1)))
      atTop (nhds 1) := by
  have hr := errorRate_tends.comp cutoff_tends
  have hupper : Tendsto (fun n => 1+2*errorRate (cutoff n)) atTop (nhds 1) := by
    simpa [Function.comp_def] using (hr.const_mul 2).const_add 1
  have hsmall : ∀ᶠ n in atTop, errorRate (cutoff n) < 1/2 :=
    (tendsto_order.mp hr).2 _ (by norm_num)
  have hlarge : ∀ᶠ n in atTop, 2 ≤ cutoff n := tendsto_atTop.mp cutoff_tends 2
  let x (n : ℕ) := coefficient n / (term n (cutoff n) + term n (cutoff n + 1))
  have hbounds : ∀ᶠ n in atTop, 1 ≤ x n ∧ x n ≤ 1+2*errorRate (cutoff n) := by
    filter_upwards [hlarge, hsmall] with n ht hs using peak_ratio ht hs.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

end OMA.X_mo_415141

open OMA.X_mo_415141 in
theorem OMA.solution : type_of% @OMA.S_mo_415141.main := by
  exact asymptotic
