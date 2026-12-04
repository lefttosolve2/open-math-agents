import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1_H2_R1

-- Step Erdos288.erdos_288.variants.i2_card_eq_1.R1.H2.R1.H2.R1.H1: no solution with a >= 800 and 2a <= b < 2.7a, hence finitely many.
-- Proof: sum <= log(b/(a-1)) <= 1 - 1/400 forces S = 1 - 1/den with den <= 400; a 2-adic argument
-- gives 2 * den > b + 1 - a > 800.
-- Credit: @prenjith

namespace OMA.E288StepB

open Finset

/-- The interval harmonic sum over `ℕ`. -/
noncomputable def S (a b : ℕ) : ℚ := ∑ n ∈ Icc a b, (n : ℚ)⁻¹

/-- `T a = 1/a + ... + 1/(2a-1)`. -/
noncomputable def T (a : ℕ) : ℚ := ∑ n ∈ Ico a (2 * a), (n : ℚ)⁻¹

lemma T_succ (a : ℕ) (ha : 1 ≤ a) :
    T (a + 1) = T a + ((2 * a : ℕ) : ℚ)⁻¹ + ((2 * a + 1 : ℕ) : ℚ)⁻¹ - (a : ℚ)⁻¹ := by
  unfold T
  have h1 : ∑ n ∈ Ico a (2 * a + 2), (n : ℚ)⁻¹
      = ∑ n ∈ Ico a (2 * a), (n : ℚ)⁻¹ + ((2 * a : ℕ) : ℚ)⁻¹ + ((2 * a + 1 : ℕ) : ℚ)⁻¹ := by
    rw [show 2 * a + 2 = (2 * a + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega)]
  have h2 : ∑ n ∈ Ico a (2 * a + 2), (n : ℚ)⁻¹
      = (a : ℚ)⁻¹ + ∑ n ∈ Ico (a + 1) (2 * a + 2), (n : ℚ)⁻¹ :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  rw [show 2 * (a + 1) = 2 * a + 2 by ring]
  linarith

lemma T_le (a : ℕ) (ha : 2 ≤ a) : T a ≤ 5 / 6 := by
  induction a, ha using Nat.le_induction with
  | base => simp [T, Finset.sum_Ico_succ_top]; norm_num
  | succ a ha ih =>
    rw [T_succ a (by omega)]
    have hpos : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
    have key : ((2 * a : ℕ) : ℚ)⁻¹ + ((2 * a + 1 : ℕ) : ℚ)⁻¹ - (a : ℚ)⁻¹ ≤ 0 := by
      push_cast
      rw [show (a : ℚ)⁻¹ = 2 * (2 * a : ℚ)⁻¹ by field_simp]
      have : ((2 * a + 1 : ℚ))⁻¹ ≤ (2 * a : ℚ)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      linarith
    linarith

lemma S_le_T (a b : ℕ) (hb : b < 2 * a) : S a b ≤ T a := by
  unfold S T
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢
    omega
  · intros; positivity

lemma S_le_len (a b : ℕ) (ha : 1 ≤ a) : S a b ≤ ((b + 1 - a : ℕ) : ℚ) / a := by
  unfold S
  have hpos : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  calc ∑ n ∈ Icc a b, (n : ℚ)⁻¹ ≤ ∑ n ∈ Icc a b, (a : ℚ)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_Icc] at hn
        exact inv_anti₀ hpos (by exact_mod_cast hn.1)
    _ = ((b + 1 - a : ℕ) : ℚ) / a := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]

lemma S_pos (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : 0 < S a b := by
  unfold S
  apply Finset.sum_pos
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  · exact ⟨a, by simp [hab]⟩

/-- Two numbers with the same 2-adic valuation have a number of larger valuation between them. -/
lemma between (x y M : ℕ) (hx : 0 < x) (hxy : x < y)
    (hvx : padicValNat 2 x = M) (hvy : padicValNat 2 y = M) :
    ∃ z, x < z ∧ z < y ∧ M + 1 ≤ padicValNat 2 z := by
  have hy : 0 < y := by omega
  have dx : 2 ^ M ∣ x := hvx ▸ pow_padicValNat_dvd
  have dy : 2 ^ M ∣ y := hvy ▸ pow_padicValNat_dvd
  have nx : ¬ 2 ^ (M + 1) ∣ x := hvx ▸ pow_succ_padicValNat_not_dvd hx.ne'
  have ny : ¬ 2 ^ (M + 1) ∣ y := hvy ▸ pow_succ_padicValNat_not_dvd hy.ne'
  obtain ⟨u, rfl⟩ := dx
  obtain ⟨w, rfl⟩ := dy
  have hP : 0 < 2 ^ M := by positivity
  have uodd : ¬ 2 ∣ u := by
    rintro ⟨k, rfl⟩; exact nx ⟨k, by ring⟩
  have wodd : ¬ 2 ∣ w := by
    rintro ⟨k, rfl⟩; exact ny ⟨k, by ring⟩
  have huw : u < w := by
    by_contra h; push Not at h
    exact absurd (Nat.mul_le_mul_left (2 ^ M) h) (by omega)
  have huw2 : u + 1 < w := by omega
  refine ⟨2 ^ M * (u + 1), ?_, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_left (by omega) hP
  · exact Nat.mul_lt_mul_of_pos_left huw2 hP
  · have h2 : 2 ∣ u + 1 := by omega
    obtain ⟨k, hk⟩ := h2
    have hz : 2 ^ M * (u + 1) ≠ 0 := by positivity
    rw [← padicValNat_dvd_iff_le hz]
    exact ⟨k, by rw [hk]; ring⟩

/-- The 2-adic valuation of an interval harmonic sum is minus the largest 2-adic valuation of an
element of the interval. -/
lemma val_S (a : ℕ) (ha : 1 ≤ a) (b : ℕ) (hab : a ≤ b) :
    ∃ M : ℕ, padicValRat 2 (S a b) = -(M : ℤ) ∧ (∀ n ∈ Icc a b, padicValNat 2 n ≤ M) ∧
      ∃ n ∈ Icc a b, padicValNat 2 n = M := by
  induction b, hab using Nat.le_induction with
  | base =>
    refine ⟨padicValNat 2 a, ?_, ?_, ⟨a, by simp, rfl⟩⟩
    · simp [S, padicValRat.inv, padicValRat.of_nat]
    · intro n hn; simp at hn; rw [hn]
  | succ b hab ih =>
    obtain ⟨M, hM, hle, n, hn, hnM⟩ := ih
    have hS : S a (b + 1) = S a b + ((b + 1 : ℕ) : ℚ)⁻¹ := by
      unfold S; rw [Finset.sum_Icc_succ_top (by omega)]
    set v := padicValNat 2 (b + 1) with hv
    have hne : v ≠ M := by
      intro hvM
      simp only [Finset.mem_Icc] at hn
      obtain ⟨z, hz1, hz2, hz3⟩ := between n (b + 1) M (by omega) (by omega) hnM (hvM ▸ hv.symm)
      have := hle z (by simp only [Finset.mem_Icc]; omega)
      omega
    have hpos : 0 < S a b := S_pos a b ha hab
    have hinv : ((b + 1 : ℕ) : ℚ)⁻¹ ≠ 0 := by positivity
    have hval : padicValRat 2 (((b + 1 : ℕ) : ℚ)⁻¹) = -(v : ℤ) := by
      rw [padicValRat.inv, padicValRat.of_nat]
    have hsum : S a b + ((b + 1 : ℕ) : ℚ)⁻¹ ≠ 0 := by positivity
    have key : padicValRat 2 (S a b) ≠ padicValRat 2 (((b + 1 : ℕ) : ℚ)⁻¹) := by
      rw [hM, hval]; intro h; apply hne; omega
    refine ⟨max M v, ?_, ?_, ?_⟩
    · rw [hS, padicValRat.add_eq_min hsum hpos.ne' hinv key, hM, hval]
      push_cast; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rcases (show m ≤ b ∨ m = b + 1 by omega) with h | h
      · exact le_trans (hle m (by simp only [Finset.mem_Icc]; omega)) (le_max_left _ _)
      · rw [h]; exact le_max_right _ _
    · rcases le_total v M with h | h
      · exact ⟨n, by simp only [Finset.mem_Icc] at hn ⊢; omega, by rw [max_eq_left h]; exact hnM⟩
      · exact ⟨b + 1, by simp only [Finset.mem_Icc]; omega, by rw [max_eq_right h]⟩

lemma den_dvd (q : ℚ) (M : ℕ) (hq : padicValRat 2 q = -(M : ℤ)) : 2 ^ M ∣ q.den := by
  have hd : q.den ≠ 0 := q.den_nz
  unfold padicValRat at hq
  have h0 : 0 ≤ padicValInt 2 q.num := by positivity
  rw [padicValNat_dvd_iff_le hd]
  omega

/-- The regime `b < 2a` has no solution with `a ≥ 16`. -/
lemma key (a b : ℕ) (ha : 16 ≤ a) (hab : a ≤ b) (hb : b < 2 * a)
    (hcond : ((S a b).den : ℤ) ∣ (S a b).num + 1) : False := by
  set r := S a b with hr
  have rpos : 0 < r := S_pos a b (by omega) hab
  have rle : r ≤ 5 / 6 := le_trans (S_le_T a b hb) (T_le a (by omega))
  have hnum : 0 < r.num := Rat.num_pos.mpr rpos
  have hden : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
  have hrq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hlt : r.num < r.den := by
    have : (r.num : ℚ) < r.den := by
      have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
      have : (r.num : ℚ) / r.den < 1 := by rw [← hrq]; linarith
      rwa [div_lt_one hd] at this
    exact_mod_cast this
  obtain ⟨k, hk⟩ := hcond
  have hk1 : k = 1 := by
    have hk0 : 0 < k := by
      by_contra h; push Not at h; nlinarith
    by_contra h
    have : 2 ≤ k := by omega
    nlinarith
  subst hk1
  have heq : r.num = r.den - 1 := by linarith
  have hdq : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hr2 : r = 1 - 1 / (r.den : ℚ) := by
    have hnq : (r.num : ℚ) = (r.den : ℚ) - 1 := by exact_mod_cast heq
    calc r = (r.num : ℚ) / (r.den : ℚ) := hrq
      _ = 1 - 1 / (r.den : ℚ) := by rw [hnq]; field_simp
  have dle : r.den ≤ 6 := by
    have : 1 / (6 : ℚ) ≤ 1 / (r.den : ℚ) := by linarith
    have := (one_div_le_one_div (by norm_num) hdq).mp this
    exact_mod_cast this
  have dge : 2 ≤ r.den := by
    by_contra h; push Not at h
    have : r.den = 1 := by have := r.den_pos; omega
    rw [this] at heq; simp at heq; omega
  have rhalf : 1 / 2 ≤ r := by
    rw [hr2]
    have : 1 / (r.den : ℚ) ≤ 1 / 2 :=
      (one_div_le_one_div hdq (by norm_num)).mpr (by exact_mod_cast dge)
    linarith
  have hlen : a + 7 ≤ b := by
    have h1 := S_le_len a b (by omega)
    rw [← hr] at h1
    have hapos : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
    have h2 : (1 : ℚ) / 2 * a ≤ ((b + 1 - a : ℕ) : ℚ) := by
      have := le_trans rhalf h1
      rwa [le_div_iff₀ hapos] at this
    have h3 : (a : ℚ) / 2 ≤ ((b + 1 - a : ℕ) : ℚ) := by linarith
    have h4 : a ≤ 2 * (b + 1 - a) := by
      have : (a : ℚ) ≤ 2 * ((b + 1 - a : ℕ) : ℚ) := by linarith
      exact_mod_cast this
    omega
  obtain ⟨M, hM, hle, -⟩ := val_S a (by omega) b hab
  set n := a + (8 - a % 8) % 8 with hn
  have hn8 : 8 ∣ n := by omega
  have hnmem : n ∈ Icc a b := by simp only [Finset.mem_Icc]; omega
  have hv3 : 3 ≤ padicValNat 2 n := by
    rw [← padicValNat_dvd_iff_le (by omega)]
    simpa using hn8
  have hM3 : 3 ≤ M := le_trans hv3 (hle n hnmem)
  have hdvd : 2 ^ M ∣ r.den := den_dvd r M hM
  have : 2 ^ 3 ∣ r.den := dvd_trans (pow_dvd_pow 2 hM3) hdvd
  have := Nat.le_of_dvd r.den_pos this
  omega

lemma sum_pnat (a b : ℕ+) :
    ∑ i ∈ Set.Icc a b, (i⁻¹ : ℚ) = S a b := by
  unfold S
  rw [Set.toFinset_Icc]
  refine Finset.sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    exact ⟨PNat.coe_le_coe _ _ |>.mpr hi.1, PNat.coe_le_coe _ _ |>.mpr hi.2⟩
  · intro i _ j _ h
    exact PNat.coe_injective h
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hpos : 0 < n := lt_of_lt_of_le a.pos hn.1
    refine ⟨⟨n, hpos⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · exact PNat.coe_le_coe _ _ |>.mp hn.1
    · exact PNat.coe_le_coe _ _ |>.mp hn.2
  · intro i _
    rfl


lemma inv_le_log_sub (j : ℝ) (hj : 2 ≤ j) : 1 / j ≤ Real.log j - Real.log (j - 1) := by
  have hj0 : 0 < j := by linarith
  have hj1 : 0 < j - 1 := by linarith
  have hx : 0 < j / (j - 1) := div_pos hj0 hj1
  have h := Real.one_sub_inv_le_log_of_pos hx
  rw [Real.log_div hj0.ne' hj1.ne', inv_div] at h
  have : 1 - (j - 1) / j = 1 / j := by field_simp; ring
  linarith

/-- `1/a + ... + 1/b ≤ log b - log (a - 1)`. -/
lemma S_le_log (a : ℕ) (ha : 2 ≤ a) (b : ℕ) (hab : a ≤ b) :
    ((S a b : ℚ) : ℝ) ≤ Real.log b - Real.log ((a : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have := inv_le_log_sub (a : ℝ) (by exact_mod_cast ha)
    simpa [S, one_div] using this
  | succ b hab ih =>
    have hS : S a (b + 1) = S a b + ((b + 1 : ℕ) : ℚ)⁻¹ := by
      unfold S; rw [Finset.sum_Icc_succ_top (by omega)]
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
    have h1 := inv_le_log_sub ((b : ℝ) + 1) (by linarith)
    rw [hS]; push_cast
    simp only [add_sub_cancel_right, one_div] at h1
    linarith

/-- For `a ≥ 800` and `10 b < 27 a`, the sum is at most `1 - 1/400`. -/
lemma S_le_ratio (a b : ℕ) (ha : 800 ≤ a) (hab : a ≤ b) (hb : 10 * b < 27 * a) :
    S a b ≤ 1 - 1 / 400 := by
  have hL := S_le_log a (by omega) b hab
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (800 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hratio : (b : ℝ) / ((a : ℝ) - 1) ≤ 271 / 100 := by
    rw [div_le_iff₀ ha1]
    have h1 : (10 : ℝ) * b < 27 * a := by exact_mod_cast hb
    have : (800 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have hexp : (271 / 100 : ℝ) ≤ Real.exp (1 - 1 / 400) := by
    have e1 := Real.exp_one_gt_d9
    have e2 : (1 - 1 / 400 : ℝ) = 1 + (-1 / 400) := by ring
    rw [e2, Real.exp_add]
    have e3 : (-1 / 400 : ℝ) + 1 ≤ Real.exp (-1 / 400) := Real.add_one_le_exp _
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hlog : Real.log ((b : ℝ) / ((a : ℝ) - 1)) ≤ 1 - 1 / 400 := by
    rw [Real.log_le_iff_le_exp (div_pos hbpos ha1)]
    linarith
  rw [Real.log_div hbpos.ne' ha1.ne'] at hlog
  have : ((S a b : ℚ) : ℝ) ≤ ((1 - 1 / 400 : ℚ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- Some element of `[a, b]` is divisible by `2 ^ k` when `2 ^ k ≤ b + 1 - a`. -/
lemma exists_mult (a b k : ℕ) (hk : 2 ^ k ≤ b + 1 - a) :
    ∃ m ∈ Icc a b, 2 ^ k ∣ m := by
  have hp : 0 < 2 ^ k := by positivity
  refine ⟨2 ^ k * ((a + 2 ^ k - 1) / 2 ^ k), ?_, dvd_mul_right _ _⟩
  have h1 := Nat.div_mul_le_self (a + 2 ^ k - 1) (2 ^ k)
  have h2 := Nat.lt_div_mul_add (a := a + 2 ^ k - 1) hp
  simp only [Finset.mem_Icc]
  constructor
  · rw [mul_comm]; omega
  · rw [mul_comm]; omega

/-- The denominator of an interval sum exceeds half the length of the interval. -/
lemma den_gt (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : b + 1 - a < 2 * (S a b).den := by
  obtain ⟨M, hM, hle, -⟩ := val_S a ha b hab
  set len := b + 1 - a with hlen
  have hlen0 : len ≠ 0 := by omega
  set k := Nat.log 2 len
  have hk1 : 2 ^ k ≤ len := Nat.pow_log_le_self 2 hlen0
  have hk2 : len < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) len
  obtain ⟨m, hm, hdm⟩ := exists_mult a b k hk1
  have hm0 : m ≠ 0 := by simp only [Finset.mem_Icc] at hm; omega
  have hkm : k ≤ padicValNat 2 m := (padicValNat_dvd_iff_le hm0).mp hdm
  have hkM : k ≤ M := le_trans hkm (hle m hm)
  have hdvd : 2 ^ M ∣ (S a b).den := den_dvd _ M hM
  have hle2 : 2 ^ k ≤ (S a b).den :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hkM) (Nat.le_of_dvd (S a b).den_pos hdvd)
  rw [pow_succ] at hk2
  omega

/-- No solution with `a ≥ 800` and `10 b < 27 a`. -/
lemma key2 (a b : ℕ) (ha : 800 ≤ a) (hab : a ≤ b) (h2 : 2 * a ≤ b) (hb : 10 * b < 27 * a)
    (hcond : ((S a b).den : ℤ) ∣ (S a b).num + 1) : False := by
  set r := S a b with hr
  have rpos : 0 < r := S_pos a b (by omega) hab
  have rle : r ≤ 1 - 1 / 400 := S_le_ratio a b ha hab hb
  have hnum : 0 < r.num := Rat.num_pos.mpr rpos
  have hrq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hdq : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hlt : r.num < r.den := by
    have : (r.num : ℚ) / r.den < 1 := by rw [← hrq]; linarith
    rw [div_lt_one hdq] at this
    exact_mod_cast this
  obtain ⟨k, hk⟩ := hcond
  have hk1 : k = 1 := by
    have hk0 : 0 < k := by
      by_contra h; push Not at h; nlinarith
    by_contra h
    have : 2 ≤ k := by omega
    nlinarith
  subst hk1
  have heq : r.num = r.den - 1 := by linarith
  have hr2 : r = 1 - 1 / (r.den : ℚ) := by
    have hnq : (r.num : ℚ) = (r.den : ℚ) - 1 := by exact_mod_cast heq
    calc r = (r.num : ℚ) / (r.den : ℚ) := hrq
      _ = 1 - 1 / (r.den : ℚ) := by rw [hnq]; field_simp
  have dle : r.den ≤ 400 := by
    have : 1 / (400 : ℚ) ≤ 1 / (r.den : ℚ) := by linarith
    have := (one_div_le_one_div (by norm_num) hdq).mp this
    exact_mod_cast this
  have := den_gt a b (by omega) hab
  rw [← hr] at this
  omega

theorem H2a : Set.Finite {I : ℕ+ × ℕ+ | I.1 ≤ I.2 ∧ 2 * I.1 ≤ I.2 ∧ 10 * I.2 < 27 * I.1 ∧
    let r := ∑ i ∈ Set.Icc I.1 I.2, (i⁻¹ : ℚ)
    (r.den : ℤ) ∣ r.num + 1} := by
  refine ((Set.finite_Iio (800 : ℕ+)).prod (Set.finite_Iio (2160 : ℕ+))).subset ?_
  rintro ⟨a, b⟩ ⟨hab, h2, hb, hcond⟩
  simp only [sum_pnat] at hcond
  have hab' : (a : ℕ) ≤ b := hab
  have hb' : 10 * (b : ℕ) < 27 * a := by
    have := PNat.coe_lt_coe _ _ |>.mpr hb
    simpa using this
  by_cases ha : 800 ≤ (a : ℕ)
  · have h2' : 2 * (a : ℕ) ≤ b := by
      have := PNat.coe_le_coe _ _ |>.mpr h2
      simpa using this
    exact (key2 a b ha hab' h2' hb' hcond).elim
  · simp only [Set.mem_prod, Set.mem_Iio]
    constructor
    · rw [← PNat.coe_lt_coe]; simp; omega
    · rw [← PNat.coe_lt_coe]; simp; omega

end OMA.E288StepB

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1_H2_R1.H1 :=
  OMA.E288StepB.H2a
