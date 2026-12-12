import OMAReductions.R_mo_190458_R1

open OMA.S_mo_190458 Filter Finset
open scoped Topology Nat

private lemma p_eq (j : ℕ) : prob j = ((2 : ℝ) ^ (j + 1))⁻¹ := by simp [prob]
private lemma p_pos (j : ℕ) : 0 < prob j := by unfold prob; positivity
private lemma p_le (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob; rw [pow_succ]; exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
private lemma m_le (n j : ℕ) : mode n j ≤ n := by
  unfold mode
  have h2 : 2 ≤ 2 ^ (j + 1) := by simpa using Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ j + 1)
  have := Nat.div_le_div_left (a := n + 1) h2 (by decide); omega
private lemma bm_pos {n k : ℕ} {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hkn : k ≤ n) : 0 < binMass n p k := by
  unfold binMass; have : 0 < 1 - p := by linarith
  have : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn); positivity
private lemma bm_le {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : binMass n p k ≤ 1 := by
  by_cases h : k ≤ n
  · have : 0 ≤ 1 - p := by linarith
    have hs : ∑ m ∈ range (n + 1), binMass n p m = 1 := by
      have hp := add_pow p (1 - p) n; rw [add_sub_cancel, one_pow] at hp; simpa [binMass] using hp.symm
    rw [← hs]; exact single_le_sum (fun m _ => by unfold binMass; positivity) (mem_range.mpr (by omega))
  · unfold binMass; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
private lemma c_pos (n d : ℕ) : 0 < cylinder n prob (mode n) d := by
  unfold cylinder; exact prod_pos fun j _ => bm_pos (p_pos j) (by linarith [p_le j]) (m_le n j)
private lemma c_anti (n : ℕ) : Antitone (cylinder n prob (mode n)) := by
  refine antitone_nat_of_succ_le fun d => ?_; unfold cylinder; rw [prod_range_succ]
  exact mul_le_of_le_one_right (le_of_lt (c_pos n d)) (bm_le (le_of_lt (p_pos d)) (by linarith [p_le d]) _)
private lemma exp_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 ≤ 1 - x := by linarith
  have hp : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have he : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hm := mul_le_mul_of_nonneg_left (le_trans hp (mul_le_mul_of_nonneg_right he h1x)) (Real.exp_nonneg (-2 * x))
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, show -2 * x + 2 * x = 0 by ring, Real.exp_zero, one_mul] at hm
private lemma sum_p (M d : ℕ) (h : M ≤ d) : ∑ j ∈ Ico M d, prob j ≤ (1 / 2 : ℝ) ^ M := by
  have hs : ∀ k, M ≤ k → ∑ j ∈ Ico M k, prob j = (1 / 2 : ℝ) ^ M - (1 / 2 : ℝ) ^ k := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [sum_Ico_succ_top hk, ih]; unfold prob; ring
  rw [hs d h]; exact sub_le_self _ (by positivity)
private lemma c_tail (n M d : ℕ) (hM : n + 1 < 2 ^ (M + 1)) :
    cylinder n prob (mode n) M * Real.exp (-2 * (n : ℝ) * (1 / 2 : ℝ) ^ M) ≤ cylinder n prob (mode n) d := by
  by_cases hMd : M ≤ d
  · have hsp : cylinder n prob (mode n) d = cylinder n prob (mode n) M * ∏ j ∈ Ico M d, binMass n (prob j) (mode n j) := by
      unfold cylinder; rw [← prod_range_mul_prod_Ico _ hMd]
    rw [hsp]; refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (c_pos n M))
    have ht : ∀ j ∈ Ico M d, Real.exp (-2 * (n : ℝ) * prob j) ≤ binMass n (prob j) (mode n j) := fun j hj => by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := (mem_Ico.mp hj).1; omega : M + 1 ≤ j + 1)
      have hm0 : mode n j = 0 := by unfold mode; exact Nat.div_eq_of_lt (lt_of_lt_of_le hM hp)
      rw [hm0]
      unfold binMass; simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have h1 := pow_le_pow_left₀ (Real.exp_nonneg _) (exp_le (le_of_lt (p_pos j)) (p_le j)) n
      rw [← Real.exp_nat_mul] at h1; simpa [mul_assoc, mul_left_comm, mul_comm] using h1
    have hp := prod_le_prod (fun j _ => Real.exp_nonneg _) ht; rw [← Real.exp_sum] at hp
    refine le_trans ?_ hp; rw [Real.exp_le_exp, ← mul_sum]
    have hle := sum_p M d hMd; have hn0 : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hle hn0]
  · have he : Real.exp (-2 * (n : ℝ) * (1 / 2 : ℝ) ^ M) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
    exact le_trans (mul_le_of_le_one_right (le_of_lt (c_pos n M)) he) (c_anti n (by omega))
private lemma mm_pos (n : ℕ) : 0 < modalMass n := by
  have hp : n + 1 < 2 ^ (n + 1) := by induction n with | zero => decide | succ k ih => rw [pow_succ]; omega
  exact lt_of_lt_of_le (mul_pos (c_pos n n) (Real.exp_pos _)) (le_ciInf fun d => c_tail n n d hp)
private lemma mm_le (n d : ℕ) : modalMass n ≤ cylinder n prob (mode n) d :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact le_of_lt (c_pos n m)⟩ d
private lemma f_ge {m : ℕ} : Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m ≤ (m ! : ℝ) := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  exact le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) (by positivity))
    (Stirling.le_factorial_stirling m)
private lemma f_le {m : ℕ} (hm : 1 ≤ m) : (m ! : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  have ha : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    rw [show m = (m - 1) + 1 by omega]; exact Stirling.stirlingSeq'_antitone (Nat.zero_le _)
  rw [Stirling.stirlingSeq_one] at ha; unfold Stirling.stirlingSeq at ha
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h := (div_le_iff₀ (by positivity : 0 < Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m)).mp ha
  rw [Real.sqrt_mul (by norm_num) (m : ℝ)] at h
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine le_trans h (le_of_eq ?_); field_simp [h2]
private noncomputable def g (n k : ℕ) (p : ℝ) : ℝ := ((n : ℝ) * p / k) ^ k * ((n : ℝ) * (1 - p) / (n - k : ℕ)) ^ (n - k)
private lemma bm_bd {n k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hnk : 1 ≤ n - k) (h0 : 0 < p) (h1 : p < 1) :
    (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) * g n k p ≤ binMass n p k ∧
    binMass n p k ≤ Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) * g n k p := by
  have hkn : k ≤ n := by omega
  have h1mp : 0 < 1 - p := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk0 : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hch : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k) ! : ℝ) = (n ! : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfk0 : (0 : ℝ) < (k ! : ℝ) * ((n - k) ! : ℝ) := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Nat.cast_pos.mpr (Nat.factorial_pos (n - k)))
  have hbm : binMass n p k * ((k ! : ℝ) * ((n - k) ! : ℝ)) = p ^ k * (1 - p) ^ (n - k) * (n ! : ℝ) := by
    unfold binMass; linear_combination p ^ k * (1 - p) ^ (n - k) * hch
  let Q : ℝ := ((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)
  have hpi : p ^ k * (1 - p) ^ (n - k) * ((n : ℝ) / Real.exp 1) ^ n = g n k p * Q := by
    unfold g; dsimp [Q]; rw [div_pow, div_pow, div_pow, div_pow, div_pow]
    have e0 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    have hs : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    have he : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    field_simp [pow_ne_zero k (ne_of_gt hk0), pow_ne_zero (n - k) (ne_of_gt hnk0), pow_ne_zero n e0, pow_ne_zero k e0, pow_ne_zero (n - k) e0]
    rw [mul_pow, mul_pow, mul_assoc _ (Real.exp 1 ^ k), he, ← hs]; ring
  have hsqne : Real.sqrt k * Real.sqrt (n - k : ℕ) ≠ 0 := ne_of_gt (mul_pos (Real.sqrt_pos.mpr hk0) (Real.sqrt_pos.mpr hnk0))
  have hg0 : 0 ≤ g n k p := by unfold g; positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ hfk0; rw [hbm]
    have hm := mul_le_mul (f_le hk) (f_le hnk) (by positivity) (by positivity)
    have hhi : (k ! : ℝ) * ((n - k) ! : ℝ) ≤ Real.exp 1 ^ 2 * (Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q := by
      dsimp [Q]; linarith [show (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) * (Real.exp 1 * Real.sqrt (n - k : ℕ) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) = Real.exp 1 ^ 2 * (Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q by dsimp [Q]; ring]
    have hs1 := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) * g n k p)
    have hsp : (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) * g n k p * (Real.exp 1 ^ 2 * (Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q) = Real.sqrt n * (g n k p * Q) := by
      rw [zpow_neg, zpow_two]; field_simp [hsqne, ne_of_gt (Real.exp_pos 1)]
    rw [hsp, ← hpi] at hs1
    have hs2 := mul_le_mul_of_nonneg_left (f_ge : Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ)) (by positivity : 0 ≤ p ^ k * (1 - p) ^ (n - k))
    linarith [show Real.sqrt n * (p ^ k * (1 - p) ^ (n - k) * ((n : ℝ) / Real.exp 1) ^ n) = p ^ k * (1 - p) ^ (n - k) * (Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) by ring]
  · refine le_of_mul_le_mul_right ?_ hfk0; rw [hbm]
    have hm := mul_le_mul (f_ge : Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ)) (f_ge : Real.sqrt (n - k : ℕ) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) ≤ ((n - k) ! : ℝ)) (by positivity) (by positivity)
    have hlo : (Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q ≤ (k ! : ℝ) * ((n - k) ! : ℝ) := by
      dsimp [Q]; linarith [show (Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) * (Real.sqrt (n - k : ℕ) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) = (Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q by dsimp [Q]; ring]
    have hs1 := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) * g n k p)
    have hsp : Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) * g n k p * ((Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q) = Real.exp 1 * Real.sqrt n * (g n k p * Q) := by
      field_simp [hsqne]
    rw [hsp, ← hpi] at hs1
    have hs2 := mul_le_mul_of_nonneg_left (f_le (by omega : 1 ≤ n)) (by positivity : 0 ≤ p ^ k * (1 - p) ^ (n - k))
    linarith [show Real.exp 1 * Real.sqrt n * (p ^ k * (1 - p) ^ (n - k) * ((n : ℝ) / Real.exp 1) ^ n) = p ^ k * (1 - p) ^ (n - k) * (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) by ring]
private lemma g_le {n k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hnk : 1 ≤ n - k) (h0 : 0 < p) (h1 : p < 1) : g n k p ≤ 1 := by
  have hkn : k ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk0 : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1p : 0 < 1 - p := by linarith
  have hg0 : 0 < g n k p := by unfold g; positivity
  rw [← Real.log_le_log_iff hg0 zero_lt_one, Real.log_one]; unfold g
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have l1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos hn0 h0) hk0)) (Nat.cast_nonneg k)
  have l2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos hn0 h1p) hnk0)) (Nat.cast_nonneg (n - k))
  have hs : (k : ℝ) * ((n : ℝ) * p / k - 1) + ((n - k : ℕ) : ℝ) * ((n : ℝ) * (1 - p) / (n - k : ℕ) - 1) = 0 := by
    field_simp [ne_of_gt hk0, ne_of_gt hnk0]; rw [Nat.cast_sub hkn]; ring
  linarith
private lemma g_ge {n k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hnk : 1 ≤ n - k) (h0 : 0 < p) (hh : p ≤ 1 / 2)
    (hnp : 1 / 2 ≤ (n : ℝ) * p) (hd : ((k : ℝ) - (n : ℝ) * p) ^ 2 ≤ 1) : Real.exp (-4) ≤ g n k p := by
  have hkn : k ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk0 : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1p : 1 / 2 ≤ 1 - p := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have hg0 : 0 < g n k p := by unfold g; positivity
  rw [← Real.log_le_log_iff (Real.exp_pos _) hg0, Real.log_exp]
  suffices h : Real.log ((g n k p)⁻¹) ≤ 4 by rw [Real.log_inv] at h; linarith
  have hi : (g n k p)⁻¹ = ((k : ℝ) / ((n : ℝ) * p)) ^ k * (((n - k : ℕ) : ℝ) / ((n : ℝ) * (1 - p))) ^ (n - k) := by
    unfold g; rw [mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
  rw [hi, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have l1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hk0 (mul_pos hn0 h0))) (Nat.cast_nonneg k)
  have l2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hnk0 (mul_pos hn0 h1p0))) (Nat.cast_nonneg (n - k))
  have ha : (k : ℝ) * ((k : ℝ) / ((n : ℝ) * p) - 1) + ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) - 1) =
      ((k : ℝ) - (n : ℝ) * p) ^ 2 / ((n : ℝ) * p * (1 - p)) := by
    field_simp [ne_of_gt (mul_pos hn0 h0), ne_of_gt (mul_pos hn0 h1p0)]; rw [Nat.cast_sub hkn]; ring
  have hdg : 1 / 4 ≤ (n : ℝ) * p * (1 - p) := by nlinarith
  have hfl : ((k : ℝ) - (n : ℝ) * p) ^ 2 / ((n : ℝ) * p * (1 - p)) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith
private lemma m_bd (n j : ℕ) : ((n : ℝ) + 1) * prob j - 1 < (mode n j : ℝ) ∧ (mode n j : ℝ) ≤ ((n : ℝ) + 1) * prob j := by
  let q : ℕ := 2 ^ (j + 1)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hle : (mode n j : ℝ) * q ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.div_mul_le_self (n + 1) q
  have hlt : (n : ℝ) + 1 < ((mode n j : ℝ) + 1) * q := by
    exact_mod_cast (by
      change n + 1 < ((n + 1) / q + 1) * q; rw [Nat.add_mul, one_mul, mul_comm _ q]
      have := Nat.div_add_mod (n + 1) q; have := Nat.mod_lt (n + 1) hq_pos; omega : n + 1 < (mode n j + 1) * q)
  rw [show prob j = ((q : ℝ))⁻¹ by rw [p_eq]; dsimp [q]; push_cast; rfl]
  constructor
  · have hm := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hq0); rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hq0), mul_one] at hm; linarith
  · have hm := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (le_of_lt hq0)); rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hq0), mul_one] at hm; exact hm
private lemma f_lo {n j : ℕ} (hn4 : 4 ≤ n) (hj : 2 ^ (j + 1) ≤ n + 1) :
    Real.exp (-6) / Real.sqrt 2 * (1 / Real.sqrt ((n : ℝ) * prob j)) ≤ binMass n (prob j) (mode n j) := by
  let k := mode n j; let p := prob j
  have hk1 : 1 ≤ k := Nat.div_pos hj (by positivity)
  have hk_h : k ≤ (n + 1) / 2 := by unfold k mode; exact Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ j + 1)) (by decide)
  have hnk1 : 1 ≤ n - k := by omega
  have hp0 := p_pos j; have hph := p_le j; have hp1 : p < 1 := by linarith
  have hmb := m_bd n j
  have hnp1 : 1 ≤ ((n : ℝ) + 1) * p := by
    have : (2 : ℝ) ^ (j + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
    dsimp [p]; rw [p_eq]; exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
  have hdiff : ((k : ℝ) - (n : ℝ) * p) ^ 2 ≤ 1 := by
    have : -1 < (k : ℝ) - (n : ℝ) * p := by linarith [hmb.1]
    have : (k : ℝ) - (n : ℝ) * p < 1 := by linarith [hmb.2]
    nlinarith
  have hst := (bm_bd hk1 hnk1 hp0 hp1).1
  have hgb := g_ge hk1 hnk1 hp0 hph (by linarith) hdiff
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk2 : (k : ℝ) ≤ 2 * n * p := by
    have : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
    have : ((n : ℝ) + 1) * p ≤ 2 * n * p := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hp0)
    linarith [hmb.2]
  have hsqp := mul_le_mul (Real.sqrt_le_sqrt hk2) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le n k) : ((n - k : ℕ) : ℝ) ≤ n)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrt : 1 / Real.sqrt (2 * n * p) ≤ Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
    have p1 : 0 < Real.sqrt k * Real.sqrt (n - k : ℕ) := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) p1, one_mul]; exact le_trans hsqp (le_of_eq (mul_comm _ _))
  have he6 : (Real.exp 1) ^ (-2 : ℤ) * Real.exp (-4) = Real.exp (-6) := by
    rw [zpow_neg, zpow_two, ← sq, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; norm_num
  have hsp : Real.exp (-6) / Real.sqrt 2 * (1 / Real.sqrt ((n : ℝ) * p)) = Real.exp (-6) * (1 / Real.sqrt (2 * n * p)) := by
    rw [show 2 * (n : ℝ) * p = 2 * ((n : ℝ) * p) by ring, Real.sqrt_mul (by norm_num) ((n : ℝ) * p)]; ring
  rw [hsp, ← he6]
  have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul hrt hgb (by positivity) (by positivity)) (by positivity : 0 ≤ (Real.exp 1) ^ (-2 : ℤ))
  dsimp [k, p] at hst hm2 ⊢
  linarith [show (Real.exp 1) ^ (-2 : ℤ) * (Real.exp (-4) * (1 / Real.sqrt (2 * n * prob j))) = (Real.exp 1) ^ (-2 : ℤ) * (1 / Real.sqrt (2 * n * prob j) * Real.exp (-4)) by ring,
    show (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt (mode n j) * Real.sqrt (n - mode n j : ℕ)) * g n (mode n j) (prob j)) = (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt (mode n j) * Real.sqrt (n - mode n j : ℕ))) * g n (mode n j) (prob j) by ring]
private lemma f_hi {n j : ℕ} (hn4 : 4 ≤ n) (hj : 2 ^ (j + 2) ≤ n + 1) :
    binMass n (prob j) (mode n j) ≤ Real.exp 1 * Real.sqrt 6 * (1 / Real.sqrt ((n : ℝ) * prob j)) := by
  let k := mode n j; let p := prob j
  have hj1 : 2 ^ (j + 1) ≤ n + 1 := le_trans (Nat.pow_le_pow_right (by decide) (by omega : j + 1 ≤ j + 2)) hj
  have hk1 : 1 ≤ k := Nat.div_pos hj1 (by positivity)
  have hk_h : k ≤ (n + 1) / 2 := by unfold k mode; exact Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ j + 1)) (by decide)
  have hnk1 : 1 ≤ n - k := by omega
  have hp0 := p_pos j; have hph := p_le j; have hp1 : p < 1 := by linarith
  have hmb := m_bd n j
  have hnp2 : 2 ≤ ((n : ℝ) + 1) * p := by
    have : (2 : ℝ) ^ (j + 2) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
    have : (2 : ℝ) * 2 ^ (j + 1) = 2 ^ (j + 2) := by ring
    dsimp [p]; rw [p_eq]; exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
  have hk_g : (n : ℝ) * p / 2 ≤ k := by linarith [hmb.1]
  have hnk_r : (n : ℝ) / 3 ≤ ((n - k : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 3 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n - k))
    linarith
  have hpg : (n : ℝ) ^ 2 * p / 6 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by
    have := mul_le_mul hk_g hnk_r (by positivity) (by positivity)
    linarith [show ((n : ℝ) * p / 2) * ((n : ℝ) / 3) = n ^ 2 * p / 6 by ring]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsg : (n : ℝ) * Real.sqrt p / Real.sqrt 6 ≤ Real.sqrt k * Real.sqrt (n - k : ℕ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg k), show (n : ℝ) * Real.sqrt p / Real.sqrt 6 = Real.sqrt (n ^ 2 * p / 6) by rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hn0)]]
    exact Real.sqrt_le_sqrt hpg
  have hrt : Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ)) ≤ Real.sqrt 6 * (1 / Real.sqrt ((n : ℝ) * p)) := by
    have p1 : 0 < Real.sqrt k * Real.sqrt (n - k : ℕ) := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have p2 : 0 < Real.sqrt ((n : ℝ) * p) := Real.sqrt_pos.mpr (mul_pos hn0 hp0)
    rw [one_div, ← div_eq_mul_inv, div_le_div_iff₀ p1 p2, Real.sqrt_mul (le_of_lt hn0) p]
    have p6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hsg (le_of_lt p6)
    have hl : Real.sqrt 6 * ((n : ℝ) * Real.sqrt p / Real.sqrt 6) = Real.sqrt n * (Real.sqrt n * Real.sqrt p) := by
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (le_of_lt hn0)
      field_simp [ne_of_gt p6]; linarith [congrArg (· * Real.sqrt p) hsq]
    linarith
  have hst := (bm_bd hk1 hnk1 hp0 hp1).2
  have hm1 := mul_le_of_le_one_right (by positivity : 0 ≤ Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ)))) (g_le hk1 hnk1 hp0 hp1)
  have hm2 := mul_le_mul_of_nonneg_left hrt (le_of_lt (Real.exp_pos 1))
  dsimp [p, k] at hst hm1 hm2
  linarith [show Real.exp 1 * (Real.sqrt 6 * (1 / Real.sqrt ((n : ℝ) * prob j))) = Real.exp 1 * Real.sqrt 6 * (1 / Real.sqrt ((n : ℝ) * prob j)) by ring]
private lemma s_add (K : ℕ) : ∑ j ∈ range K, ((j : ℝ) + 1) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  induction K with | zero => simp | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
private lemma s_log (n K : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 < C) :
    ∑ j ∈ range K, Real.log (C * (1 / Real.sqrt ((n : ℝ) * prob j))) =
      (K : ℝ) * Real.log C - (K : ℝ) / 2 * Real.log n + Real.log 2 / 4 * (K : ℝ) * ((K : ℝ) + 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht : ∀ j : ℕ, Real.log (C * (1 / Real.sqrt ((n : ℝ) * prob j))) = Real.log C - 1 / 2 * Real.log n + Real.log 2 / 2 * ((j : ℝ) + 1) := fun j => by
    have hp := p_pos j
    rw [one_div, Real.log_mul (ne_of_gt hC) (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hn0 hp)))),
      Real.log_inv, Real.log_sqrt (le_of_lt (mul_pos hn0 hp)), Real.log_mul (ne_of_gt hn0) (ne_of_gt hp),
      p_eq, Real.log_inv, Real.log_pow]
    push_cast; ring
  simp_rw [ht, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, s_add]; ring
private lemma sand {n : ℕ} (hn4 : 4 ≤ n) :
    |Real.log (modalMass n) / (Real.log n) ^ 2 - (-(1 / (4 * Real.log 2)))| ≤ 20 / Real.log n + 20 / (Real.log n) ^ 2 := by
  let M : ℕ := Nat.log 2 (n + 1)
  have hpl : 2 ^ M ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpg : n + 1 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 1)
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have hle1 : M ≤ 1 := by omega
    interval_cases M <;> omega
  let L : ℝ := Real.log n; let l2 : ℝ := Real.log 2
  have hl2_g : (1 / 2 : ℝ) < l2 := by dsimp [l2]; linarith [Real.log_two_gt_d9]
  have hl2_l : l2 < 1 := by dsimp [l2]; linarith [Real.log_two_lt_d9]
  have hl2_0 : 0 < l2 := by linarith
  have hL1 : 1 < L := by
    have h4 : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) (Nat.cast_le.mpr hn4)
    have he : Real.log 4 = 2 * l2 := by dsimp [l2]; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    dsimp [L]; linarith
  have hL0 : 0 < L := by linarith
  have hn4r : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
  have hMl2 : (M : ℝ) * l2 ≤ L + l2 := by
    have h1 := Real.log_le_log (by positivity) (by exact_mod_cast hpl : (2 : ℝ) ^ M ≤ n + 1)
    have h2 := Real.log_le_log (by positivity) (by linarith : (n : ℝ) + 1 ≤ 2 * n)
    rw [Real.log_pow] at h1; rw [Real.log_mul (by norm_num) (by positivity)] at h2; dsimp [L, l2]; linarith
  have hLM1 : L ≤ ((M : ℝ) + 1) * l2 := by
    have h1 := Real.log_le_log (by positivity) (by linarith : (n : ℝ) ≤ n + 1)
    have h2 := Real.log_le_log (by positivity) (le_of_lt (by exact_mod_cast hpg : (n : ℝ) + 1 < 2 ^ (M + 1)))
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h2; dsimp [L, l2]; linarith
  have hM2L : (M : ℝ) ≤ 2 * L + 2 := by nlinarith
  have hqi : ∀ K : ℝ, -(K / 2) * L + l2 / 4 * K * (K + 1) - (-(L ^ 2 / (4 * l2))) = l2 / 4 * (K - L / l2) ^ 2 + l2 / 4 * K := fun K => by
    field_simp [ne_of_gt hl2_0]; ring
  have htg : cylinder n prob (mode n) M * Real.exp (-4) ≤ modalMass n := by
    refine le_ciInf fun d => le_trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt (c_pos n M))) (c_tail n M d hpg)
    rw [Real.exp_le_exp, one_div, inv_pow]
    have hc : (n : ℝ) + 1 < 2 * (2 : ℝ) ^ M := by have := (by exact_mod_cast hpg : (n : ℝ) + 1 < 2 ^ (M + 1)); rwa [pow_succ'] at this
    have : (n : ℝ) * ((2 : ℝ) ^ M)⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hlo : -(L ^ 2 / (4 * l2)) - 20 * L - 20 ≤ Real.log (modalMass n) := by
    have h1 := Real.log_le_log (mul_pos (c_pos n M) (Real.exp_pos _)) htg
    rw [Real.log_mul (ne_of_gt (c_pos n M)) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    unfold cylinder at h1; rw [Real.log_prod fun j _ => ne_of_gt (bm_pos (p_pos j) (by linarith [p_le j]) (m_le n j))] at h1
    let Clo : ℝ := Real.exp (-6) / Real.sqrt 2
    have hC0 : 0 < Clo := by dsimp [Clo]; positivity
    have hsg : ∑ j ∈ range M, Real.log (Clo * (1 / Real.sqrt ((n : ℝ) * prob j))) ≤ ∑ j ∈ range M, Real.log (binMass n (prob j) (mode n j)) := by
      refine sum_le_sum fun j hj => Real.log_le_log (mul_pos hC0 (one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (p_pos j)))))
        (f_lo hn4 (le_trans (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hj; omega : j + 1 ≤ M)) hpl))
    rw [s_log n M (by omega) Clo hC0] at hsg
    have hCl : -7 ≤ Real.log Clo := by
      dsimp [Clo]; rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), Real.log_exp, Real.log_sqrt (by norm_num)]; linarith
    have hMC : -7 * (M : ℝ) ≤ (M : ℝ) * Real.log Clo := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have hq := hqi (M : ℝ); have hsn : 0 ≤ l2 / 4 * ((M : ℝ) - L / l2) ^ 2 + l2 / 4 * M := by positivity
    dsimp [L, l2] at hq hsn hM2L ⊢; linarith
  have hhi : Real.log (modalMass n) ≤ -(L ^ 2 / (4 * l2)) + 20 * L + 20 := by
    let K : ℕ := M - 1
    have hKM : (K : ℝ) = (M : ℝ) - 1 := by dsimp [K]; rw [Nat.cast_sub (by omega)]; simp
    have h1 := Real.log_le_log (mm_pos n) (mm_le n K)
    unfold cylinder at h1; rw [Real.log_prod fun j _ => ne_of_gt (bm_pos (p_pos j) (by linarith [p_le j]) (m_le n j))] at h1
    let Chi : ℝ := Real.exp 1 * Real.sqrt 6
    have hC0 : 0 < Chi := by dsimp [Chi]; positivity
    have hsl : ∑ j ∈ range K, Real.log (binMass n (prob j) (mode n j)) ≤ ∑ j ∈ range K, Real.log (Chi * (1 / Real.sqrt ((n : ℝ) * prob j))) :=
      sum_le_sum fun j hj => Real.log_le_log (bm_pos (p_pos j) (by linarith [p_le j]) (m_le n j))
        (f_hi hn4 (le_trans (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hj; omega : j + 2 ≤ M)) hpl))
    rw [s_log n K (by omega) Chi hC0] at hsl
    have hCh : Real.log Chi ≤ 3 := by
      dsimp [Chi]; rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), Real.log_exp]
      have h3 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsq : Real.sqrt 6 ≤ Real.exp 2 := le_trans h3 (by linarith [Real.add_one_le_exp (2 : ℝ)])
      have hl6 : Real.log (Real.sqrt 6) ≤ 2 := by have := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hsq; rwa [Real.log_exp] at this
      linarith
    have hKC : (K : ℝ) * Real.log Chi ≤ 3 * K := by nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have hdh : L / l2 ≤ M + 1 := (div_le_iff₀ hl2_0).mpr hLM1
    have hdl : (M : ℝ) - 1 ≤ L / l2 := by rw [le_div_iff₀ hl2_0]; linarith [hMl2]
    have hds : ((K : ℝ) - L / l2) ^ 2 ≤ 4 := by nlinarith [show -2 ≤ (K : ℝ) - L / l2 by linarith, show (K : ℝ) - L / l2 ≤ 0 by linarith]
    have hq := hqi (K : ℝ); have hKl : (K : ℝ) ≤ M := by linarith [hKM]
    have hqu : l2 / 4 * ((K : ℝ) - L / l2) ^ 2 + l2 / 4 * K ≤ 1 + M := by nlinarith
    dsimp [L, l2] at hq hKC hqu hKl hM2L ⊢; linarith
  have hde : -(L ^ 2 / (4 * l2)) / L ^ 2 = -(1 / (4 * l2)) := by field_simp [ne_of_gt hL0, ne_of_gt hl2_0]
  have hee : (20 * L + 20) / L ^ 2 = 20 / L + 20 / L ^ 2 := by field_simp [ne_of_gt hL0]
  rw [abs_le]; constructor
  · have hd := div_le_div_of_nonneg_right hlo (sq_nonneg L)
    rw [show (-(L ^ 2 / (4 * l2)) - 20 * L - 20) / L ^ 2 = -(L ^ 2 / (4 * l2)) / L ^ 2 - (20 * L + 20) / L ^ 2 by ring, hde, hee] at hd
    dsimp [L, l2] at hd; linarith
  · have hd := div_le_div_of_nonneg_right hhi (sq_nonneg L)
    rw [show (-(L ^ 2 / (4 * l2)) + 20 * L + 20) / L ^ 2 = -(L ^ 2 / (4 * l2)) / L ^ 2 + (20 * L + 20) / L ^ 2 by ring, hde, hee] at hd
    dsimp [L, l2] at hd; linarith

theorem OMA.solution : OMA.R_mo_190458_R1.H3 := by
  refine ⟨mm_pos, ?_⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (20 : ℝ) / Real.log n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have h2 : Tendsto (fun n : ℕ => (20 : ℝ) / (Real.log n) ^ 2) atTop (𝓝 0) := by
    have hm := h1.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop ht)
    rw [mul_zero] at hm; exact hm.congr fun n => by rw [div_mul_div_comm, mul_one, ← sq]
  refine squeeze_zero_norm' ?_ (by simpa using h1.add h2)
  filter_upwards [eventually_ge_atTop 4] with n hn4
  simpa [Real.norm_eq_abs] using sand hn4
