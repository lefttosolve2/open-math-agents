import OMAStatements.S_oeis_a320586

-- Problem: A320586
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): sigma_odd(k) = sum over m with k = m(2i+1) of k/m, and C(n,k) k = n C(n-1,k-1), so
-- a(N+1) = (N+1) 2^N sum_{m=1}^{N+1} (1/m) B_m(N), where B_m(N) is the Binomial(N,1/2) mass of the
-- residue class m-1 mod 2m. A total-variation argument gives |B_m(N) - 1/(2m)| <= 2 C(N,N/2)/2^N for
-- every m, and C(N,N/2)^2 N <= 4^N, so the error is at most 12 N^(-1/4) (harmonic sum <= 1 + log).
-- Hence a(n)/(n 2^n) -> (1/2) sum 1/(2m^2) = pi^2/24.

open Finset Filter Topology

namespace OMA.Oeis_a320586Proof
open OMA.S_oeis_a320586


/-- decomposition of a range sum into residue classes -/
lemma sum_range_mul (f : ℕ → ℝ) (q K : ℕ) :
    ∑ j ∈ range (q * K), f j = ∑ i ∈ range K, ∑ r ∈ range q, f (q * i + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

lemma telescope_abs (f : ℕ → ℝ) (a s : ℕ) :
    |f (a + s) - f a| ≤ ∑ t ∈ range s, |f (a + t + 1) - f (a + t)| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    calc |f (a + (s + 1)) - f a| = |(f (a + s + 1) - f (a + s)) + (f (a + s) - f a)| := by
          congr 1; rw [← add_assoc]; ring
      _ ≤ |f (a + s + 1) - f (a + s)| + |f (a + s) - f a| := abs_add_le _ _
      _ ≤ _ := by linarith

lemma class_diff (f : ℕ → ℝ) (q K r r' : ℕ) (hr : r ≤ r') (hr' : r' < q) :
    |∑ i ∈ range K, f (q * i + r') - ∑ i ∈ range K, f (q * i + r)| ≤
      ∑ j ∈ range (q * K), |f (j + 1) - f j| := by
  rw [← sum_sub_distrib, sum_range_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s := ⟨r' - r, by omega⟩
  rw [← add_assoc]
  refine (telescope_abs f (q * i + r) s).trans ?_
  have : ∑ t ∈ range s, |f (q * i + r + t + 1) - f (q * i + r + t)| =
      ∑ t ∈ Ico r (r + s), |f (q * i + t + 1) - f (q * i + t)| := by
    rw [sum_Ico_eq_sum_range]; simp only [add_tsub_cancel_left, add_assoc]
  rw [this]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht; simp only [mem_Ico] at ht; simp only [mem_range]; omega
  · intros; exact abs_nonneg _

/-- AP lemma: one residue class has about 1/q of the mass. -/
lemma AP (f : ℕ → ℝ) (q K r : ℕ) (hr : r < q) :
    |(q : ℝ) * ∑ i ∈ range K, f (q * i + r) - ∑ j ∈ range (q * K), f j| ≤
      q * ∑ j ∈ range (q * K), |f (j + 1) - f j| := by
  rw [sum_range_mul, sum_comm]
  have : (q : ℝ) * ∑ i ∈ range K, f (q * i + r) = ∑ r' ∈ range q, ∑ i ∈ range K, f (q * i + r) := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [this, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r' ∈ range q, |∑ i ∈ range K, f (q * i + r) - ∑ i ∈ range K, f (q * i + r')|
      ≤ ∑ r' ∈ range q, ∑ j ∈ range (q * K), |f (j + 1) - f j| := by
        apply sum_le_sum
        intro r' hr''
        rw [mem_range] at hr''
        rcases le_total r r' with h | h
        · rw [abs_sub_comm]; exact class_diff f q K r r' h hr''
        · exact class_diff f q K r' r h hr
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- total variation of a binomial row -/
lemma choose_succ_le_of_half_le (N t : ℕ) (h : N / 2 ≤ t) : N.choose (t + 1) ≤ N.choose t := by
  rcases lt_or_ge t N with ht | ht
  · have e1 : N.choose (t + 1) = N.choose (N - (t + 1)) := (Nat.choose_symm (by omega)).symm
    have e2 : N.choose t = N.choose (N - (t + 1) + 1) := by
      rw [show N - (t + 1) + 1 = N - t by omega]; exact (Nat.choose_symm (by omega)).symm
    by_cases hlt : N - (t + 1) < N / 2
    · rw [e1, e2]; exact Nat.choose_le_succ_of_lt_half_left hlt
    · have : N - (t + 1) = t := by omega
      rw [e1, this]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

lemma telescope2 (g : ℕ → ℝ) (h L : ℕ) :
    ∑ t ∈ range L, (g (h + t) - g (h + t + 1)) = g h - g (h + L) := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, ih, ← add_assoc]; ring

lemma TV_choose (N L : ℕ) :
    ∑ t ∈ range L, |(N.choose (t + 1) : ℝ) - N.choose t| ≤ 2 * N.choose (N / 2) := by
  set h := N / 2
  have hL : ∑ t ∈ range L, |(N.choose (t + 1) : ℝ) - N.choose t| ≤
      ∑ t ∈ range (L + h), |(N.choose (t + 1) : ℝ) - N.choose t| :=
    sum_le_sum_of_subset_of_nonneg (by intro x hx; simp only [mem_range] at *; omega) (fun _ _ _ => abs_nonneg _)
  refine hL.trans ?_
  rw [show L + h = h + L by ring, sum_range_add]
  have h1 : ∑ t ∈ range h, |(N.choose (t + 1) : ℝ) - N.choose t| =
      ∑ t ∈ range h, ((N.choose (t + 1) : ℝ) - N.choose t) := by
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    apply abs_of_nonneg
    have := Nat.choose_le_succ_of_lt_half_left (n := N) (r := t) ht
    rw [sub_nonneg]; exact_mod_cast this
  have h2 : ∑ t ∈ range L, |(N.choose (h + t + 1) : ℝ) - N.choose (h + t)| =
      ∑ t ∈ range L, ((N.choose (h + t) : ℝ) - N.choose (h + t + 1)) := by
    apply sum_congr rfl; intro t _
    rw [abs_sub_comm]; apply abs_of_nonneg
    have := choose_succ_le_of_half_le N (h + t) (by omega)
    rw [sub_nonneg]; exact_mod_cast this
  rw [h1, h2, sum_range_sub (fun t => (N.choose t : ℝ))]
  rw [telescope2 (fun t => (N.choose t : ℝ)) h L]
  have : (0 : ℝ) ≤ N.choose 0 := by positivity
  have : (0 : ℝ) ≤ N.choose (h + L) := by positivity
  linarith

/-- central binomial bound -/
lemma cb_even (n : ℕ) : (Nat.centralBinom n) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.succ_mul_centralBinom_succ n
    have key : ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 * (2 * (n + 1) + 1) ≤ (n + 1) ^ 2 * 16 ^ (n + 1) := by
      rw [e, pow_succ]
      have : (2 * (2 * n + 1)) ^ 2 * (2 * (n + 1) + 1) ≤ (2 * n + 1) * ((n + 1) ^ 2 * 16) := by
        ring_nf; nlinarith
      calc (2 * (2 * n + 1) * Nat.centralBinom n) ^ 2 * (2 * (n + 1) + 1)
          = ((2 * (2 * n + 1)) ^ 2 * (2 * (n + 1) + 1)) * Nat.centralBinom n ^ 2 := by ring
        _ ≤ ((2 * n + 1) * ((n + 1) ^ 2 * 16)) * Nat.centralBinom n ^ 2 := Nat.mul_le_mul_right _ this
        _ = (n + 1) ^ 2 * 16 * (Nat.centralBinom n ^ 2 * (2 * n + 1)) := by ring
        _ ≤ (n + 1) ^ 2 * 16 * 16 ^ n := Nat.mul_le_mul_left _ ih
        _ = (n + 1) ^ 2 * (16 ^ n * 16) := by ring
    have : (n + 1) ^ 2 * (Nat.centralBinom (n + 1) ^ 2 * (2 * (n + 1) + 1)) ≤ (n + 1) ^ 2 * 16 ^ (n + 1) := by
      calc _ = ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 * (2 * (n + 1) + 1) := by ring
        _ ≤ _ := key
    exact Nat.le_of_mul_le_mul_left this (by positivity)

lemma cb (N : ℕ) : (N.choose (N / 2)) ^ 2 * N ≤ 4 ^ N := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
  · have := cb_even n
    rw [Nat.centralBinom] at this
    rw [show 2 * n / 2 = n by omega]
    calc _ ≤ (2 * n).choose n ^ 2 * (2 * n + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ n := this
      _ = 4 ^ (2 * n) := by rw [pow_mul]; norm_num
  · have := cb_even n
    rw [Nat.centralBinom] at this
    rw [show (2 * n + 1) / 2 = n by omega]
    have h1 : (2 * n + 1).choose n ≤ 2 * (2 * n).choose n := by
      rw [show 2 * n + 1 = (2 * n) + 1 by rfl]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have e : (2 * n + 1).choose n = (2 * n).choose (n - 1) + (2 * n).choose n := by
          have := Nat.choose_succ_succ (2 * n) (n - 1); simp only [Nat.succ_eq_add_one] at this; rwa [show n - 1 + 1 = n by omega] at this
        rw [e]
        have := Nat.choose_le_middle (n - 1) (2 * n)
        rw [show 2 * n / 2 = n by omega] at this
        omega
    calc (2 * n + 1).choose n ^ 2 * (2 * n + 1) ≤ (2 * (2 * n).choose n) ^ 2 * (2 * n + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 2)
      _ = 4 * ((2 * n).choose n ^ 2 * (2 * n + 1)) := by ring
      _ ≤ 4 * 16 ^ n := Nat.mul_le_mul_left _ this
      _ = 4 ^ (2 * n + 1) := by rw [pow_succ, pow_mul]; norm_num; ring


lemma oddDiv_eq (k n : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (oddDivSum k : ℝ) = ∑ i ∈ range n, if (2 * i + 1) ∣ k then ((2 * i + 1 : ℕ) : ℝ) else 0 := by
  rw [← sum_filter, oddDivSum, Nat.cast_sum]
  have hinj : Set.InjOn (fun i => 2 * i + 1) ↑((range n).filter (fun i => (2 * i + 1) ∣ k)) := by
    intro x _ y _ h; simp only at h; omega
  have himg := sum_image (s := (range n).filter (fun i => (2 * i + 1) ∣ k))
    (f := fun d : ℕ => (d : ℝ)) (g := fun i : ℕ => 2 * i + 1) hinj
  rw [← himg]
  congr 1
  ext d
  simp only [mem_image, mem_filter, mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdk, hk0⟩, j, rfl⟩
    have := Nat.le_of_dvd (by omega) hdk
    exact ⟨j, ⟨by omega, hdk⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hdk⟩, rfl⟩
    exact ⟨⟨hdk, by omega⟩, ⟨i, rfl⟩⟩

lemma ind_sum (d k n : ℕ) (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (if d ∣ k then (d : ℝ) else 0) = ∑ m ∈ Icc 1 n, if m * d = k then (d : ℝ) else 0 := by
  by_cases h : d ∣ k
  · rw [if_pos h]
    have : ∀ m, (m * d = k ↔ m = k / d) := by
      intro m; constructor
      · rintro rfl; rw [Nat.mul_div_cancel _ (by omega)]
      · rintro rfl; exact Nat.div_mul_cancel h
    simp only [this]
    rw [sum_ite_eq']
    have hdk := Nat.le_of_dvd (by omega) h
    rw [if_pos]
    simp only [mem_Icc]
    constructor
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    · exact (Nat.div_le_self _ _).trans hkn
  · rw [if_neg h]
    symm; apply sum_eq_zero; intro m _
    rw [if_neg]; rintro rfl; exact h (Dvd.intro_left m rfl)

lemma identity (N : ℕ) :
    (a (N + 1) : ℝ) = (N + 1 : ℝ) * ∑ m ∈ Icc 1 (N + 1),
      (1 / (m : ℝ)) * ∑ i ∈ range (N + 1), (N.choose (2 * m * i + (m - 1)) : ℝ) := by
  set n := N + 1 with hn
  have step1 : (a n : ℝ) = ∑ k ∈ Icc 1 n, ∑ i ∈ range n, ∑ m ∈ Icc 1 n,
      if m * (2 * i + 1) = k then (n.choose k : ℝ) * ((2 * i + 1 : ℕ) : ℝ) else 0 := by
    rw [a, Nat.cast_sum]
    apply sum_congr rfl; intro k hk; rw [mem_Icc] at hk
    rw [Nat.cast_mul, oddDiv_eq k n hk.1 hk.2, mul_sum]
    apply sum_congr rfl; intro i _
    rw [ind_sum (2 * i + 1) k n (by omega) hk.1 hk.2, mul_sum]
    apply sum_congr rfl; intro m _
    split_ifs <;> simp
  rw [step1, sum_comm]
  have step2 : ∀ i ∈ range n, ∑ k ∈ Icc 1 n, ∑ m ∈ Icc 1 n,
      (if m * (2 * i + 1) = k then (n.choose k : ℝ) * ((2 * i + 1 : ℕ) : ℝ) else 0) =
      ∑ m ∈ Icc 1 n, (n : ℝ) * ((1 / (m : ℝ)) * (N.choose (2 * m * i + (m - 1)) : ℝ)) := by
    intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro m hm; rw [mem_Icc] at hm
    rw [sum_ite_eq]
    have hk : n.choose (m * (2 * i + 1)) * (m * (2 * i + 1)) = n * N.choose (2 * m * i + (m - 1)) := by
      have e := Nat.add_one_mul_choose_eq N (2 * m * i + (m - 1))
      rw [show 2 * m * i + (m - 1) + 1 = m * (2 * i + 1) by
        rw [show m = (m - 1) + 1 by omega]; ring_nf; omega] at e
      rw [hn]; linarith
    have hk' : ((n.choose (m * (2 * i + 1)) : ℕ) : ℝ) * ((m : ℝ) * ((2 * i + 1 : ℕ) : ℝ)) =
        (n : ℝ) * (N.choose (2 * m * i + (m - 1)) : ℝ) := by exact_mod_cast hk
    have hm0 : (m : ℝ) ≠ 0 := by have : 0 < m := by omega
                                 positivity
    split_ifs with hmem
    · field_simp; linarith
    · rw [mem_Icc, not_and_or] at hmem
      rcases hmem with h | h
      · exfalso; apply h; nlinarith
      · push Not at h
        have e : m * (2 * i + 1) = 2 * m * i + m := by ring
        rw [Nat.choose_eq_zero_of_lt (by omega : N < 2 * m * i + (m - 1))]
        simp
  rw [sum_congr rfl step2, sum_comm, mul_sum]
  apply sum_congr rfl; intro m _
  rw [← mul_sum, ← mul_sum, hn]; push_cast; ring

noncomputable def Bm (N m : ℕ) : ℝ := (∑ i ∈ range (N + 1), (N.choose (2 * m * i + (m - 1)) : ℝ)) / 2 ^ N
noncomputable def eps (N : ℕ) : ℝ := 2 * (N.choose (N / 2) : ℝ) / 2 ^ N

lemma Bm_close (N m : ℕ) (hm : 1 ≤ m) : |Bm N m - 1 / (2 * m)| ≤ eps N := by
  have hAP := AP (fun j => (N.choose j : ℝ)) (2 * m) (N + 1) (m - 1) (by omega)
  have hTV := TV_choose N (2 * m * (N + 1))
  have htot : ∑ j ∈ range (2 * m * (N + 1)), (N.choose j : ℝ) = 2 ^ N := by
    rw [← sum_subset (s₁ := range (N + 1))]
    · have := Nat.sum_range_choose N
      exact_mod_cast this
    · intro x hx; simp only [mem_range] at *; nlinarith
    · intro x _ hx; simp only [mem_range, not_lt] at hx
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [htot] at hAP
  have hq : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by have : 0 < 2 * m := by omega
                                              exact_mod_cast this
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have key : |((2 * m : ℕ) : ℝ) * ∑ i ∈ range (N + 1), (N.choose (2 * m * i + (m - 1)) : ℝ) - 2 ^ N| ≤
      ((2 * m : ℕ) : ℝ) * (2 * (N.choose (N / 2) : ℝ)) :=
    hAP.trans (mul_le_mul_of_nonneg_left hTV hq.le)
  have e : Bm N m - 1 / (2 * m) =
      (((2 * m : ℕ) : ℝ) * ∑ i ∈ range (N + 1), (N.choose (2 * m * i + (m - 1)) : ℝ) - 2 ^ N) /
        (((2 * m : ℕ) : ℝ) * 2 ^ N) := by
    unfold Bm; push_cast; field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hq h2N), div_le_iff₀ (mul_pos hq h2N), eps]
  refine key.trans (le_of_eq ?_)
  field_simp

lemma harm_le (n : ℕ) : ∑ m ∈ Icc 1 n, 1 / (m : ℝ) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

lemma err_bound (N : ℕ) (hN : 1 ≤ N) :
    eps N * (1 + Real.log (N + 1 : ℕ)) ≤ 12 * (N : ℝ) ^ (-(4⁻¹ : ℝ)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set u := (N : ℝ) ^ ((4 : ℕ)⁻¹ : ℝ) with hu
  have hu4 : u ^ 4 = N := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have hu1 : 1 ≤ u := Real.one_le_rpow hNr (by norm_num)
  have hneg : (N : ℝ) ^ (-(4⁻¹ : ℝ)) = u⁻¹ := by
    rw [Real.rpow_neg (by linarith)]; simp [hu]
  rw [hneg]
  -- c = C/2^N, c^2 N ≤ 1
  set c := (N.choose (N / 2) : ℝ) / 2 ^ N
  have hc0 : 0 ≤ c := by positivity
  have hcb : c ^ 2 * N ≤ 1 := by
    have := cb N
    have h' : ((N.choose (N / 2) : ℕ) : ℝ) ^ 2 * N ≤ (4 : ℝ) ^ N := by exact_mod_cast this
    have : (4 : ℝ) ^ N = (2 ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this] at h'
    have h2 : (0 : ℝ) < (2 ^ N) ^ 2 := by positivity
    simp only [c, div_pow]
    rw [div_mul_eq_mul_div, div_le_one h2]; exact h'
  have hcu : c * u ^ 2 ≤ 1 := by
    rw [← hu4] at hcb
    have : (c * u ^ 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (c * u ^ 2 - 1)]
  have hlog : Real.log (N + 1 : ℕ) ≤ 1 + 4 * u := by
    have h1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * N) := by
      apply Real.log_le_log (by positivity); push_cast; linarith
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 := Real.log_le_rpow_div (x := (N : ℝ)) (by linarith) (show (0 : ℝ) < ((4 : ℕ) : ℝ)⁻¹ by norm_num)
    have h3 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [← hu] at h2
    have : u / ((4 : ℕ) : ℝ)⁻¹ = 4 * u := by push_cast; field_simp
    rw [this] at h2
    linarith
  unfold eps
  have e2 : 2 * (N.choose (N / 2) : ℝ) / 2 ^ N = 2 * c := by simp only [c]; ring
  rw [e2]
  have hupos : 0 < u := by linarith
  rw [show 12 * u⁻¹ = 12 / u by ring, le_div_iff₀ hupos]
  have h5 : c * u ≤ 1 := by nlinarith
  have hl0 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have h6 : 2 * c * (1 + Real.log ((N + 1 : ℕ) : ℝ)) * u ≤ 2 * c * (2 + 4 * u) * u := by
    apply mul_le_mul_of_nonneg_right _ hupos.le
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

theorem limit : Tendsto (fun N : ℕ => ∑ m ∈ Icc 1 (N + 1), (1 / (m : ℝ)) * Bm N m) atTop
    (𝓝 (Real.pi ^ 2 / 12)) := by
  set g : ℕ → ℝ := fun m => 1 / (2 * (m : ℝ) ^ 2)
  have hg : HasSum g (Real.pi ^ 2 / 12) := by
    have h := hasSum_zeta_two.mul_left (1 / 2)
    have e1 : (fun i : ℕ => 1 / 2 * (1 / (i : ℝ) ^ 2)) = g := by
      funext i; simp only [g]; rw [div_mul_div_comm, one_mul]
    have e2 : (1 / 2 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 12 := by ring
    rw [e1, e2] at h; exact h
  have hP : Tendsto (fun N : ℕ => ∑ m ∈ Icc 1 (N + 1), g m) atTop (𝓝 (Real.pi ^ 2 / 12)) := by
    have h1 := hg.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    refine h1.congr (fun N => ?_)
    simp only [Function.comp]
    have : Icc 1 (N + 1) = (range (N + 2)).erase 0 := by
      ext x; simp only [mem_Icc, mem_erase, mem_range]; omega
    rw [this, ← sum_erase_add _ _ (mem_range.mpr (by omega : 0 < N + 2))]
    simp [g]
  have herr : Tendsto (fun N : ℕ => 12 * (N : ℝ) ^ (-(4⁻¹ : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 4⁻¹ by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul 12
    simpa using this
  have hdiff : Tendsto (fun N : ℕ => ∑ m ∈ Icc 1 (N + 1), (1 / (m : ℝ)) * Bm N m -
      ∑ m ∈ Icc 1 (N + 1), g m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_eq_abs, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Icc 1 (N + 1), |1 / (m : ℝ) * Bm N m - g m|
        ≤ ∑ m ∈ Icc 1 (N + 1), 1 / (m : ℝ) * eps N := by
          apply sum_le_sum; intro m hm; rw [mem_Icc] at hm
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1
          have : 1 / (m : ℝ) * Bm N m - g m = 1 / (m : ℝ) * (Bm N m - 1 / (2 * m)) := by
            simp only [g]; field_simp
          rw [this, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (Bm_close N m hm.1) (by positivity)
      _ = eps N * ∑ m ∈ Icc 1 (N + 1), 1 / (m : ℝ) := by rw [← sum_mul, mul_comm]
      _ ≤ eps N * (1 + Real.log (N + 1 : ℕ)) := by
          apply mul_le_mul_of_nonneg_left (harm_le (N + 1)); unfold eps; positivity
      _ ≤ _ := err_bound N hN
  have := hP.add hdiff
  simp only [add_zero, add_sub_cancel] at this
  exact this

theorem final : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => Real.pi ^ 2 / 24 * 2 ^ n * (n : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  rw [← tendsto_add_atTop_iff_nat 1]
  have hpi : Real.pi ^ 2 / 12 ≠ 0 := by positivity
  have h := limit.div_const (Real.pi ^ 2 / 12)
  rw [div_self hpi] at h
  refine h.congr (fun N => ?_)
  simp only [Pi.div_apply]
  rw [identity N]
  have hB : ∀ m, ∑ i ∈ range (N + 1), (N.choose (2 * m * i + (m - 1)) : ℝ) = 2 ^ N * Bm N m := by
    intro m; unfold Bm; field_simp
  simp only [hB]
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  have hs : ∑ m ∈ Icc 1 (N + 1), 1 / (m : ℝ) * (2 ^ N * Bm N m) =
      2 ^ N * ∑ m ∈ Icc 1 (N + 1), 1 / (m : ℝ) * Bm N m := by
    rw [mul_sum]; apply sum_congr rfl; intro m _; ring
  rw [hs]
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring


end OMA.Oeis_a320586Proof

open OMA.Oeis_a320586Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a320586.main := final
