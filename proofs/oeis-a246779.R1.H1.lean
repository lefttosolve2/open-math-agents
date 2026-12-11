import OMAReductions.R_oeis_a246779_R1

-- Step oeis-a246779.R1.H1: hypothesis H1 of reduction oeis-a246779.R1
-- Credit: @josephabickel
-- H1 := ∀ v N : ℕ, ∃ n : ℕ, N≤n ∧ (v:ℤ)<b n

namespace OeisA246779H1

open OMA.S_oeis_a246779

private lemma prime_isPrime {n : ℕ} (hn : 1 ≤ n) : (prime n).Prime := by
  unfold prime
  exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (n - 1)

private lemma prime_strictMono : StrictMono (fun k => prime (k + 1)) := by
  intro a b hab
  unfold prime
  simpa using Nat.nth_strictMono Nat.infinite_setOf_prime hab

private lemma prime_le_prime {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : prime a ≤ prime b := by
  have h1 : a - 1 ≤ b - 1 := by omega
  have h2 := prime_strictMono.monotone h1
  simpa [Nat.sub_add_cancel ha, Nat.sub_add_cancel (ha.trans hab)] using h2

private lemma le_prime {n : ℕ} (hn : 1 ≤ n) : n ≤ prime n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have hp := (prime_isPrime (n := 1) le_rfl).two_le
      simpa using (show 1 ≤ prime 1 by omega)
    · have hk1 : 1 ≤ k := by omega
      have hlt : prime k < prime (k + 1) := by
        have h := prime_strictMono (show k - 1 < k by omega)
        simpa [Nat.sub_add_cancel hk1] using h
      have := ih hk1
      omega

private lemma count_prime_eq {n : ℕ} (hn : 1 ≤ n) : Nat.count Nat.Prime (prime n) = n - 1 := by
  unfold prime
  exact Nat.count_nth_of_infinite Nat.infinite_setOf_prime (n - 1)

private lemma rpow_lower {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (p : ℝ) + (p : ℝ) * Real.log (p : ℝ) / (n : ℝ) ≤
      (p : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  rw [Real.rpow_add hp0, Real.rpow_one, Real.rpow_def_of_pos hp0]
  have hexp : 1 + Real.log (p : ℝ) / (n : ℝ) ≤ Real.exp (Real.log (p : ℝ) * (1 / (n : ℝ))) := by
    rw [mul_one_div]
    linarith [Real.add_one_le_exp (Real.log (p : ℝ) / (n : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left hexp hp0.le
  rw [mul_add, mul_one, ← mul_div_assoc] at hmul
  exact hmul

private lemma four_pow_le_central (s : ℕ) : 4 ^ s ≤ (2 * s + 1) * (2 * s).choose s := by
  have h4 : 4 ^ s = 2 ^ (2 * s) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← Nat.sum_range_choose (2 * s)]
  calc
    ∑ j ∈ Finset.range (2 * s + 1), (2 * s).choose j
        ≤ ∑ _j ∈ Finset.range (2 * s + 1), (2 * s).choose s := by
          apply Finset.sum_le_sum
          intro j _
          have hm := Nat.choose_le_middle j (2 * s)
          simpa [Nat.mul_div_cancel_left s (by omega : 0 < 2)] using hm
    _ = (2 * s + 1) * (2 * s).choose s := by
          simp

private lemma factorization_factorial_eq {p : ℕ} (hp : p.Prime) (B : ℕ) :
    ∀ n : ℕ, n < p ^ B →
      n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hlt
    have hlt' : n < p ^ B := by omega
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih hlt']
    have hstep : ∀ i ∈ Finset.Ico 1 B,
        (n + 1) / p ^ i = n / p ^ i + if p ^ i ∣ n + 1 then 1 else 0 := by
      intro i _
      exact Nat.succ_div
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_comm]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    set v := (n + 1).factorization p
    have hv_lt : v < B := by
      have hdvd : p ^ v ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
      have hle : p ^ v ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      by_contra hge
      have hB : p ^ B ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have hfilt : (Finset.Ico 1 B).filter (fun i => p ^ i ∣ n + 1) = Finset.Ico 1 (v + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico]
      rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)]
      change (1 ≤ i ∧ i < B) ∧ i ≤ v ↔ 1 ≤ i ∧ i < v + 1
      omega
    rw [hfilt, Nat.card_Ico]
    omega

private lemma pow_factorization_choose_le (s p : ℕ) (hs : 1 ≤ s) (hp : p.Prime) :
    p ^ ((2 * s).choose s).factorization p ≤ 2 * s := by
  have hchoose_pos : 0 < (2 * s).choose s := Nat.choose_pos (by omega)
  have hfact_s : s.factorial ≠ 0 := Nat.factorial_ne_zero s
  have hmul : (2 * s).choose s * (s.factorial * s.factorial) = (2 * s).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show s ≤ 2 * s by omega)
    simpa [show 2 * s - s = s by omega, mul_assoc] using h
  have hval : ((2 * s).choose s).factorization p +
      (s.factorial.factorization p + s.factorial.factorization p) =
      (2 * s).factorial.factorization p := by
    have h1 := congrArg (fun x => x.factorization p) hmul
    rw [Nat.factorization_mul hchoose_pos.ne' (mul_ne_zero hfact_s hfact_s),
      Nat.factorization_mul hfact_s hfact_s] at h1
    simpa [Finsupp.add_apply] using h1
  set B := Nat.log p (2 * s) + 1
  have hlt_2s : 2 * s < p ^ B := Nat.lt_pow_succ_log_self hp.one_lt (2 * s)
  have hlt_s : s < p ^ B := by omega
  have hleg_2s : (2 * s).factorial.factorization p = ∑ i ∈ Finset.Ico 1 B, (2 * s) / p ^ i :=
    factorization_factorial_eq hp B (2 * s) hlt_2s
  have hleg_s : s.factorial.factorization p = ∑ i ∈ Finset.Ico 1 B, s / p ^ i :=
    factorization_factorial_eq hp B s hlt_s
  have hle_log : ((2 * s).choose s).factorization p ≤ Nat.log p (2 * s) := by
    have hsum_le : (2 * s).factorial.factorization p ≤
        (s.factorial.factorization p + s.factorial.factorization p) +
        Nat.log p (2 * s) := by
      rw [hleg_2s, hleg_s]
      calc
        ∑ i ∈ Finset.Ico 1 B, 2 * s / p ^ i
            ≤ ∑ i ∈ Finset.Ico 1 B, (s / p ^ i + s / p ^ i + 1) := by
              apply Finset.sum_le_sum
              intro i _
              have h1 : p ^ i * (s / p ^ i) + s % p ^ i = s := Nat.div_add_mod s (p ^ i)
              have h2 : s % p ^ i < p ^ i := Nat.mod_lt s (pow_pos hp.pos i)
              have h3 : 2 * s < p ^ i * (s / p ^ i + s / p ^ i + 2) := by
                have : 2 * s = p ^ i * (s / p ^ i + s / p ^ i) + 2 * (s % p ^ i) := by
                  ring_nf at h1 ⊢; omega
                nlinarith
              have hlt : 2 * s / p ^ i < s / p ^ i + s / p ^ i + 2 :=
                (Nat.div_lt_iff_lt_mul (pow_pos hp.pos i)).mpr (by simpa [mul_comm] using h3)
              omega
        _ = (∑ i ∈ Finset.Ico 1 B, s / p ^ i + ∑ i ∈ Finset.Ico 1 B, s / p ^ i) +
            Nat.log p (2 * s) := by
              simp [B, Finset.sum_add_distrib]
    omega
  calc
    p ^ ((2 * s).choose s).factorization p ≤ p ^ Nat.log p (2 * s) :=
      Nat.pow_le_pow_right hp.pos hle_log
    _ ≤ 2 * s := Nat.pow_log_le_self p (by omega)

private lemma central_le_pow_count (s : ℕ) (hs : 1 ≤ s) :
    (2 * s).choose s ≤ (2 * s) ^ Nat.count Nat.Prime (2 * s + 1) := by
  have hpos : (2 * s).choose s ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hprod := Nat.prod_factorization_pow_eq_self hpos
  rw [Finsupp.prod] at hprod
  have hsub : ((2 * s).choose s).factorization.support ⊆
      (Finset.range (2 * s + 1)).filter Nat.Prime := by
    intro p hp
    have hpm : p ∈ ((2 * s).choose s).primeFactors := by
      simpa [Nat.support_factorization] using hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd : p ∣ (2 * s).choose s := Nat.dvd_of_mem_primeFactors hpm
    have hchoose_dvd : (2 * s).choose s ∣ (2 * s).factorial := by
      refine ⟨s.factorial * (2 * s - s).factorial, ?_⟩
      rw [← mul_assoc]
      exact (Nat.choose_mul_factorial_mul_factorial (show s ≤ 2 * s by omega)).symm
    have hdvd_fac : p ∣ (2 * s).factorial := dvd_trans hdvd hchoose_dvd
    have hle : p ≤ 2 * s := hprime.dvd_factorial.mp hdvd_fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  have h1 : (2 * s).choose s ≤ (2 * s) ^ ((2 * s).choose s).factorization.support.card := by
    conv_lhs => rw [← hprod]
    calc
      ∏ p ∈ ((2 * s).choose s).factorization.support, p ^ ((2 * s).choose s).factorization p
          ≤ ∏ _p ∈ ((2 * s).choose s).factorization.support, (2 * s) := by
            apply Finset.prod_le_prod'
            intro p hp
            have hpm : p ∈ ((2 * s).choose s).primeFactors := by
              simpa [Nat.support_factorization] using hp
            exact pow_factorization_choose_le s p hs (Nat.prime_of_mem_primeFactors hpm)
      _ = (2 * s) ^ ((2 * s).choose s).factorization.support.card := by
            simp
  have hcard : ((2 * s).choose s).factorization.support.card ≤ Nat.count Nat.Prime (2 * s + 1) := by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_le_card hsub
  exact h1.trans (Nat.pow_le_pow_right (by omega) hcard)

private lemma two_mul_four_pow_add_one_le_nine_pow : ∀ k : ℕ, 2 ≤ k → 2 * 4 ^ k + 1 ≤ 9 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h2 : k < 2
    · interval_cases k
      · omega
      · norm_num
    · have := ih (by omega)
      have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      have hpow9 : 9 ^ (k + 1) = 9 * 9 ^ k := by ring
      omega

private lemma quad_lt_two_pow : ∀ k : ℕ, 10 ≤ k → 2 * k ^ 2 + k + 2 < 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h10 : k < 10
    · interval_cases k <;> omega
    · have hih := ih (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      nlinarith

end OeisA246779H1

theorem OMA.solution : OMA.R_oeis_a246779_R1.H1 := by
  open OeisA246779H1 OMA.S_oeis_a246779 in
  intro v N
  by_contra hcontra
  push Not at hcontra
  set M : ℕ := max (max N 1) (Nat.ceil (Real.exp (2 * (v : ℝ) + 18)))
  have hM1 : 1 ≤ M := le_trans (le_max_right N 1) (le_max_left _ _)
  have hMN : N ≤ M := le_trans (le_max_left N 1) (le_max_left _ _)
  have hlogM : 2 * (v : ℝ) + 18 ≤ Real.log (prime M : ℝ) := by
    have hce : Real.exp (2 * (v : ℝ) + 18) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hMp : (M : ℝ) ≤ (prime M : ℝ) := by exact_mod_cast le_prime hM1
    have hle := Real.log_le_log (Real.exp_pos _) (hce.trans hMp)
    rwa [Real.log_exp] at hle
  have hdouble : ∀ m : ℕ, M ≤ m → 9 * prime m ≤ prime (2 * m) := by
    intro m hm
    have hm1 : 1 ≤ m := hM1.trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpm_ge_m : (m : ℝ) ≤ (prime m : ℝ) := by exact_mod_cast le_prime hm1
    have hstep : ∀ i ∈ Finset.range m,
        8 * (prime m : ℝ) / (m : ℝ) ≤ (prime (m + i + 1) : ℝ) - (prime (m + i) : ℝ) := by
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      set n := m + i
      have hn1 : 1 ≤ n := by omega
      have hnN : N ≤ n := by omega
      have hbn : b n ≤ (v : ℤ) := hcontra n hnN
      unfold b at hbn
      have hfloor_le : (⌊(prime n : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))⌋ : ℝ) ≤
          (prime (n + 1) : ℝ) + (v : ℝ) := by
        exact_mod_cast (show ⌊(prime n : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))⌋ ≤ (prime (n + 1) : ℤ) + v by omega)
      have hrpow_lt : (prime n : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)) <
          (prime (n + 1) : ℝ) + (v : ℝ) + 1 := by
        linarith [Int.lt_floor_add_one ((prime n : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))]
      have hrlow := rpow_lower (p := prime n) (n := n) (le_trans hn1 (le_prime hn1)) hn1
      have hpm_le_pn : (prime m : ℝ) ≤ (prime n : ℝ) := by
        exact_mod_cast prime_le_prime hm1 (by omega)
      have hlog_n : 2 * (v : ℝ) + 18 ≤ Real.log (prime n : ℝ) := by
        have hMp_le : (prime M : ℝ) ≤ (prime n : ℝ) := by
          exact_mod_cast prime_le_prime hM1 (by omega)
        have hMp_pos : (0 : ℝ) < (prime M : ℝ) := by
          exact_mod_cast (prime_isPrime hM1).pos
        exact hlogM.trans (Real.log_le_log hMp_pos hMp_le)
      have hn_le : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hpm_pos : (0 : ℝ) < (prime m : ℝ) := Nat.cast_pos.mpr (prime_isPrime hm1).pos
      have hfrac1 : (prime m : ℝ) * (2 * (v : ℝ) + 18) / (2 * (m : ℝ)) ≤
          (prime n : ℝ) * Real.log (prime n : ℝ) / (n : ℝ) := by
        have hnum : (prime m : ℝ) * (2 * (v : ℝ) + 18) ≤ (prime n : ℝ) * Real.log (prime n : ℝ) := by
          have hvpos : (0 : ℝ) ≤ 2 * (v : ℝ) + 18 := by positivity
          exact mul_le_mul hpm_le_pn hlog_n hvpos (by positivity)
        have hden : (prime n : ℝ) * Real.log (prime n : ℝ) / (2 * (m : ℝ)) ≤
            (prime n : ℝ) * Real.log (prime n : ℝ) / (n : ℝ) := by
          apply div_le_div_of_nonneg_left _ hn_pos hn_le
          have : (0 : ℝ) ≤ Real.log (prime n : ℝ) := by linarith
          positivity
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hden
      have hfrac2 : (v : ℝ) + 1 + 8 * (prime m : ℝ) / (m : ℝ) ≤
          (prime m : ℝ) * (2 * (v : ℝ) + 18) / (2 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
        have h1 : (8 * (prime m : ℝ) / (m : ℝ)) * (2 * (m : ℝ)) = 16 * (prime m : ℝ) := by
          field_simp
          ring
        have h2 : ((v : ℝ) + 1) * (2 * (m : ℝ)) ≤ ((v : ℝ) + 1) * (2 * (prime m : ℝ)) := by
          nlinarith
        linarith
      linarith
    have hsum_le := Finset.sum_le_sum hstep
    have hlhs : ∑ _i ∈ Finset.range m, (8 * (prime m : ℝ) / (m : ℝ)) = 8 * (prime m : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have hrhs : ∑ i ∈ Finset.range m, ((prime (m + i + 1) : ℝ) - (prime (m + i) : ℝ)) =
        (prime (2 * m) : ℝ) - (prime m : ℝ) := by
      have h := Finset.sum_range_sub (fun i => (prime (m + i) : ℝ)) m
      simpa [two_mul, add_assoc] using h
    rw [hlhs, hrhs] at hsum_le
    have h9 : (9 * prime m : ℝ) ≤ (prime (2 * m) : ℝ) := by linarith
    exact_mod_cast h9
  have hpow9 : ∀ k : ℕ, 9 ^ k ≤ prime (2 ^ k * M) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      exact le_trans hM1 (le_prime hM1)
    | succ k ih =>
      have hm : M ≤ 2 ^ k * M := Nat.le_mul_of_pos_left M (pow_pos (by omega) k)
      have hd := hdouble (2 ^ k * M) hm
      rw [show 2 * (2 ^ k * M) = 2 ^ (k + 1) * M by ring] at hd
      calc
        9 ^ (k + 1) = 9 * 9 ^ k := by ring
        _ ≤ 9 * prime (2 ^ k * M) := Nat.mul_le_mul_left 9 ih
        _ ≤ prime (2 ^ (k + 1) * M) := hd
  set k : ℕ := max 10 M
  have hk10 : 10 ≤ k := le_max_left 10 M
  have hkM : M ≤ k := le_max_right 10 M
  have hk2 : 2 ≤ k := by omega
  set s : ℕ := 4 ^ k
  have hs1 : 1 ≤ s := Nat.one_le_pow k 4 (by omega)
  have hbound1 : 4 ^ s ≤ (2 * s + 1) * (2 * s) ^ Nat.count Nat.Prime (2 * s + 1) :=
    (four_pow_le_central s).trans (Nat.mul_le_mul_left _ (central_le_pow_count s hs1))
  have h2s_le_p : 2 * s + 1 ≤ prime (2 ^ k * M) :=
    (two_mul_four_pow_add_one_le_nine_pow k hk2).trans (hpow9 k)
  have hcount_le : Nat.count Nat.Prime (2 * s + 1) ≤ 2 ^ k * M := by
    have hmono : Nat.count Nat.Prime (2 * s + 1) ≤ Nat.count Nat.Prime (prime (2 ^ k * M)) :=
      Nat.count_monotone Nat.Prime h2s_le_p
    have hn1 : 1 ≤ 2 ^ k * M := Nat.mul_pos (pow_pos (by omega) k) hM1
    rw [count_prime_eq hn1] at hmono
    omega
  have h2s_eq : 2 * s = 2 ^ (2 * k + 1) := by
    dsimp only [s]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ']
  have h2s1_le : 2 * s + 1 ≤ 2 ^ (2 * k + 2) := by
    have h2 : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by ring
    rw [h2s_eq, h2]
    have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  have h4s_eq : 4 ^ s = 2 ^ (2 * 4 ^ k) := by
    dsimp only [s]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hrhs_le : (2 * s + 1) * (2 * s) ^ Nat.count Nat.Prime (2 * s + 1) ≤
      2 ^ (2 * k + 2 + (2 * k + 1) * (2 ^ k * M)) := by
    calc
      (2 * s + 1) * (2 * s) ^ Nat.count Nat.Prime (2 * s + 1)
          ≤ 2 ^ (2 * k + 2) * (2 * s) ^ (2 ^ k * M) := by
            apply Nat.mul_le_mul h2s1_le
            exact Nat.pow_le_pow_right (by omega) hcount_le
      _ = 2 ^ (2 * k + 2) * (2 ^ (2 * k + 1)) ^ (2 ^ k * M) := by rw [h2s_eq]
      _ = 2 ^ (2 * k + 2 + (2 * k + 1) * (2 ^ k * M)) := by rw [← pow_mul, ← pow_add]
  have hpow_le : 2 ^ (2 * 4 ^ k) ≤ 2 ^ (2 * k + 2 + (2 * k + 1) * (2 ^ k * M)) := by
    rw [← h4s_eq]
    exact hbound1.trans hrhs_le
  have hexp_le : 2 * 4 ^ k ≤ 2 * k + 2 + (2 * k + 1) * (2 ^ k * M) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
  have hquad : 2 * k ^ 2 + k + 2 < 2 ^ k := quad_lt_two_pow k hk10
  have h4k : 4 ^ k = 2 ^ k * 2 ^ k := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  have h2k_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hcontra2 : 2 * k + 2 + (2 * k + 1) * (2 ^ k * M) < 2 * 4 ^ k := by
    rw [h4k]
    have hM_le : (2 * k + 1) * M ≤ 2 * k ^ 2 + k := by nlinarith
    have h1 : (2 * k + 1) * (2 ^ k * M) = 2 ^ k * ((2 * k + 1) * M) := by ring
    rw [h1]
    have h2 : 2 * k + 2 ≤ 2 * 2 ^ k := by nlinarith
    have h3 : 2 ^ k * ((2 * k + 1) * M) ≤ 2 ^ k * (2 * k ^ 2 + k) :=
      Nat.mul_le_mul_left _ hM_le
    nlinarith
  omega
