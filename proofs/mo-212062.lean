import OMAStatements.S_mo_212062
import Mathlib

/-!
# Proof of MathOverflow 212062

We construct `a n := n + ∑ m ∈ Finset.range (n + 1), m! * bit n m`, where `bit n m = (n / 2 ^ m) % 2`.
- `StrictMono a` holds because incrementing `n ↦ n + 1` flips a block `0, …, r - 1` of binary
  bits from `1` to `0` and bit `r` from `0` to `1`, and `∑ m < r, m! ≤ r!` for every `r`.
- Superpolynomial growth: for `n ≥ 1`, `K = Nat.log 2 n` has `bit n K = 1`, so `a n ≥ K!`.
- Subexponential growth: for `m > Nat.log 2 n`, `bit n m = 0`, so `a n ≤ n + (K + 1)! ≤ 2^((K+1)^2+1)`.
- Periodicity modulo every prime `p`: for `m ≥ p`, `p ∣ m!`, while for `m < p`, `bit n m` has
  period `2^p`, so `a (n + p * 2^p) ≡ a n [MOD p]` for all `n`.
-/

namespace OMA.P_mo_212062

open Filter

private def bit (n m : ℕ) : ℕ := (n / 2 ^ m) % 2

private def seq (n : ℕ) : ℕ :=
  n + ∑ m ∈ Finset.range (n + 1), Nat.factorial m * bit n m

private lemma bit_eq_zero_of_lt_pow {n m : ℕ} (h : n < 2 ^ m) : bit n m = 0 := by
  simp [bit, Nat.div_eq_of_lt h]

private lemma seq_eq_sum_of_lt_pow {n M : ℕ} (hM : n < 2 ^ M) :
    seq n = n + ∑ m ∈ Finset.range M, Nat.factorial m * bit n m := by
  unfold seq
  congr 1
  rcases le_or_gt (n + 1) M with hle | hgt
  · rw [← Finset.sum_range_add_sum_Ico _ hle]
    have hzero : ∑ m ∈ Finset.Ico (n + 1) M, Nat.factorial m * bit n m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_ge : n + 1 ≤ m := (Finset.mem_Ico.1 hm).1
      have hpow : n < 2 ^ m :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [bit_eq_zero_of_lt_pow hpow]
    omega
  · have hle : M ≤ n + 1 := hgt.le
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have hzero : ∑ m ∈ Finset.Ico M (n + 1), Nat.factorial m * bit n m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_ge : M ≤ m := (Finset.mem_Ico.1 hm).1
      have hpow : n < 2 ^ m :=
        lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) hm_ge)
      simp [bit_eq_zero_of_lt_pow hpow]
    omega

private lemma sum_factorial_le (r : ℕ) :
    ∑ m ∈ Finset.range r, Nat.factorial m ≤ Nat.factorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    rcases r with _ | r
    · simp
    · have hfac : Nat.factorial (r + 1) ≤ (r + 1) * Nat.factorial (r + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      nlinarith

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 0 < k) :
    ∃ r q : ℕ, k = 2 ^ r * (2 * q + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases heven : k % 2 = 0
    · have hk2_pos : 0 < k / 2 := Nat.div_pos (Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero heven)) (by norm_num)
      have hk2_lt : k / 2 < k := Nat.div_lt_self hk (by norm_num)
      rcases ih (k / 2) hk2_lt hk2_pos with ⟨r, q, hrq⟩
      refine ⟨r + 1, q, ?_⟩
      have hk_eq : k = 2 * (k / 2) := by omega
      rw [hk_eq, hrq, pow_succ']
      ring
    · refine ⟨0, k / 2, ?_⟩
      omega

private lemma bit_succ_lt {n r q m : ℕ} (h : n + 1 = 2 ^ r * (2 * q + 1)) (hm : m < r) :
    bit n m = 1 ∧ bit (n + 1) m = 0 := by
  have hsplit : r = m + 1 + (r - m - 1) := by omega
  let t : ℕ := 2 ^ (r - m - 1) * (2 * q + 1)
  have ht_pos : 0 < t := by positivity
  have h1 : n + 1 = 2 ^ m * (2 * t) := by
    rw [h, hsplit, pow_add, pow_add, pow_one]
    dsimp [t]
    ring
  have hdiv_succ : (n + 1) / 2 ^ m = 2 * t := by
    rw [h1, Nat.mul_div_right _ (by positivity)]
  have h2 : n = 2 ^ m * (2 * t - 1) + (2 ^ m - 1) := by
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have ht1 : 1 ≤ 2 * t := by omega
    zify [hp, ht1] at h1 ⊢
    linarith
  have hdiv_n : n / 2 ^ m = 2 * t - 1 := by
    rw [h2, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Nat.sub_lt (by positivity) Nat.zero_lt_one),
      add_zero]
  refine ⟨?_, ?_⟩
  · simp [bit, hdiv_n]
    omega
  · simp [bit, hdiv_succ]

private lemma bit_succ_eq {n r q : ℕ} (h : n + 1 = 2 ^ r * (2 * q + 1)) :
    bit n r = 0 ∧ bit (n + 1) r = 1 := by
  have hp : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
  have hdiv_succ : (n + 1) / 2 ^ r = 2 * q + 1 := by
    rw [h, Nat.mul_div_right _ (by positivity)]
  have h2 : n = 2 ^ r * (2 * q) + (2 ^ r - 1) := by
    zify [hp] at h ⊢
    linarith
  have hdiv_n : n / 2 ^ r = 2 * q := by
    rw [h2, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Nat.sub_lt (by positivity) Nat.zero_lt_one),
      add_zero]
  refine ⟨?_, ?_⟩
  · simp [bit, hdiv_n]
  · simp [bit, hdiv_succ]

private lemma bit_succ_gt {n r q m : ℕ} (h : n + 1 = 2 ^ r * (2 * q + 1)) (hm : r < m) :
    bit n m = bit (n + 1) m := by
  let Q : ℕ := (2 * q + 1) / 2 ^ (m - r)
  let R : ℕ := (2 * q + 1) % 2 ^ (m - r)
  have hR_pos : 0 < R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    have hdvd : 2 ^ (m - r) ∣ 2 * q + 1 := Nat.dvd_of_mod_eq_zero hR0
    have h2dvd : 2 ∣ 2 * q + 1 := (dvd_pow_self 2 (by omega)).trans hdvd
    omega
  have hR_lt : R < 2 ^ (m - r) := Nat.mod_lt _ (by positivity)
  have hm_eq : m = r + (m - r) := by omega
  have h1 : n + 1 = 2 ^ m * Q + 2 ^ r * R := by
    calc
      n + 1 = 2 ^ r * (2 ^ (m - r) * Q + R) := by
        rw [h, Nat.div_add_mod]
      _ = (2 ^ r * 2 ^ (m - r)) * Q + 2 ^ r * R := by ring
      _ = 2 ^ m * Q + 2 ^ r * R := by rw [← pow_add, ← hm_eq]
  have hrR_ge : 1 ≤ 2 ^ r * R := Nat.mul_pos (by positivity) hR_pos
  have hrR_lt : 2 ^ r * R < 2 ^ m := by
    calc
      2 ^ r * R < 2 ^ r * 2 ^ (m - r) := Nat.mul_lt_mul_of_pos_left hR_lt (by positivity)
      _ = 2 ^ m := by rw [← pow_add, ← hm_eq]
  have h2 : n = 2 ^ m * Q + (2 ^ r * R - 1) := by
    zify [hrR_ge] at h1 ⊢
    linarith
  have hdiv1 : (n + 1) / 2 ^ m = Q := by
    rw [h1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrR_lt, add_zero]
  have hdiv0 : n / 2 ^ m = Q := by
    rw [h2, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hrR_lt), add_zero]
  simp [bit, hdiv0, hdiv1]

private lemma seq_strictMono : StrictMono seq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hltM0 : n < 2 ^ (n + 2) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hltM1 : n + 1 < 2 ^ (n + 2) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [seq_eq_sum_of_lt_pow hltM0, seq_eq_sum_of_lt_pow hltM1]
  rcases exists_two_pow_mul_odd (n + 1) (Nat.succ_pos n) with ⟨r, q, hrq⟩
  have hr_lt : r < n + 2 := by
    have h2r : 2 ^ r ≤ n + 1 := by
      rw [hrq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2r' : 2 ^ r < 2 ^ (n + 2) := lt_of_le_of_lt h2r hltM1
    by_contra hge
    have : 2 ^ (n + 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsplit0 : ∑ m ∈ Finset.range (n + 2), Nat.factorial m * bit n m =
      (∑ m ∈ Finset.range r, Nat.factorial m * bit n m) + Nat.factorial r * bit n r +
        ∑ m ∈ Finset.Ico (r + 1) (n + 2), Nat.factorial m * bit n m := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ n + 2), Finset.sum_range_succ]
  have hsplit1 : ∑ m ∈ Finset.range (n + 2), Nat.factorial m * bit (n + 1) m =
      (∑ m ∈ Finset.range r, Nat.factorial m * bit (n + 1) m) + Nat.factorial r * bit (n + 1) r +
        ∑ m ∈ Finset.Ico (r + 1) (n + 2), Nat.factorial m * bit (n + 1) m := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ n + 2), Finset.sum_range_succ]
  have hlow0 : ∑ m ∈ Finset.range r, Nat.factorial m * bit n m ≤ Nat.factorial r := by
    calc
      ∑ m ∈ Finset.range r, Nat.factorial m * bit n m
          = ∑ m ∈ Finset.range r, Nat.factorial m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [(bit_succ_lt hrq (Finset.mem_range.1 hm)).1, mul_one]
      _ ≤ Nat.factorial r := sum_factorial_le r
  have hmid0 : Nat.factorial r * bit n r = 0 := by
    rw [(bit_succ_eq hrq).1, mul_zero]
  have hmid1 : Nat.factorial r * bit (n + 1) r = Nat.factorial r := by
    rw [(bit_succ_eq hrq).2, mul_one]
  have hhigh : ∑ m ∈ Finset.Ico (r + 1) (n + 2), Nat.factorial m * bit n m =
      ∑ m ∈ Finset.Ico (r + 1) (n + 2), Nat.factorial m * bit (n + 1) m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [bit_succ_gt hrq (by have := (Finset.mem_Ico.1 hm).1; omega)]
  have hsum_le : ∑ m ∈ Finset.range (n + 2), Nat.factorial m * bit n m ≤
      ∑ m ∈ Finset.range (n + 2), Nat.factorial m * bit (n + 1) m := by
    rw [hsplit0, hsplit1, hmid0, hmid1, hhigh]
    omega
  omega

private lemma prod_Ico_one_eq_factorial (K : ℕ) :
    ∏ m ∈ Finset.Ico 1 (K + 1), m = Nat.factorial K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ K + 1), ih, Nat.factorial_succ, mul_comm]

private lemma seq_superpoly : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, n ^ k < seq n := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    have hle : n ≤ seq n := by
      unfold seq
      omega
    simp only [pow_zero]
    omega
  · let M : ℕ := 2 ^ (2 * k + 4)
    let K₀ : ℕ := max (2 * M) k
    rw [eventually_atTop]
    refine ⟨2 ^ K₀, fun n hn => ?_⟩
    let K : ℕ := Nat.log 2 n
    have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
    have hK_ge : K₀ ≤ K := Nat.le_log_of_pow_le (by norm_num) hn
    have hK_pow_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
    have hn_lt_pow : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hK_le_n : K ≤ n := le_trans (Nat.lt_two_pow_self.le) hK_pow_le
    have hbitK : bit n K = 1 := by
      have h1 : 1 ≤ n / 2 ^ K := Nat.div_pos hK_pow_le (by positivity)
      have h2 : n / 2 ^ K < 2 := by
        refine Nat.div_lt_of_lt_mul ?_
        rwa [← pow_succ]
      have hdiv : n / 2 ^ K = 1 := by omega
      simp [bit, hdiv]
    have hfac_le_seq : Nat.factorial K ≤ seq n := by
      unfold seq
      have hmem : K ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
      have hsingle := Finset.single_le_sum (f := fun m => Nat.factorial m * bit n m)
        (fun _ _ => Nat.zero_le _) hmem
      rw [hbitK, mul_one] at hsingle
      omega
    have h2MK : 2 * M ≤ K := le_trans (le_max_left _ _) hK_ge
    have hkK : k ≤ K := le_trans (le_max_right _ _) hK_ge
    have hM_le_K : M ≤ K := by omega
    have hfac_prod : (∏ m ∈ Finset.Ico (M + 1) (K + 1), m) ≤ Nat.factorial K := by
      have hcon := Finset.prod_Ico_consecutive (fun m : ℕ => m) (by omega : 1 ≤ M + 1)
        (by omega : M + 1 ≤ K + 1)
      rw [prod_Ico_one_eq_factorial K, prod_Ico_one_eq_factorial M] at hcon
      rw [← hcon]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos M)
    have hpow_le_prod : M ^ (K - M) ≤ ∏ m ∈ Finset.Ico (M + 1) (K + 1), m := by
      calc
        M ^ (K - M) = ∏ _m ∈ Finset.Ico (M + 1) (K + 1), M := by
          rw [Finset.prod_const, Nat.card_Ico, show K + 1 - (M + 1) = K - M by omega]
        _ ≤ ∏ m ∈ Finset.Ico (M + 1) (K + 1), m := by
          refine Finset.prod_le_prod' fun m hm => ?_
          rw [Finset.mem_Ico] at hm
          omega
    have hM_ge : 16 ≤ M := by
      have : 4 ≤ 2 * k + 4 := by omega
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (2 * k + 4) := Nat.pow_le_pow_right (by norm_num) this
    have hk_lt_M : k < M :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hK_le_double : K ≤ 2 * (K - M) := by omega
    have hk_lt_4 : k < 4 * (K - M) := by omega
    have hexp_lt : k * (K + 1) < (2 * k + 4) * (K - M) := by
      calc
        k * (K + 1) = k * K + k := by ring
        _ < k * (2 * (K - M)) + 4 * (K - M) :=
          add_lt_add_of_le_of_lt (Nat.mul_le_mul_left k hK_le_double) hk_lt_4
        _ = (2 * k + 4) * (K - M) := by ring
    have hn_pow_lt : n ^ k < 2 ^ (k * (K + 1)) := by
      calc
        n ^ k < (2 ^ (K + 1)) ^ k := Nat.pow_lt_pow_left hn_lt_pow hk_pos.ne'
        _ = 2 ^ (k * (K + 1)) := by rw [← pow_mul, mul_comm]
    have h2pow_lt : 2 ^ (k * (K + 1)) < M ^ (K - M) := by
      have hpow_eq : M ^ (K - M) = 2 ^ ((2 * k + 4) * (K - M)) := by
        dsimp [M]
        rw [← pow_mul]
      rw [hpow_eq]
      exact Nat.pow_lt_pow_right (by norm_num) hexp_lt
    exact lt_trans hn_pow_lt (lt_of_lt_of_le h2pow_lt (hpow_le_prod.trans (hfac_prod.trans hfac_le_seq)))

private lemma cube_le_two_pow : ∀ K : ℕ, 10 ≤ K → K ^ 3 ≤ 2 ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have hK1 : 10 * K ≤ K * K := Nat.mul_le_mul_right K hK
    have hK2 : 10 * (K * K) ≤ K * (K * K) := Nat.mul_le_mul_right (K * K) hK
    have hK3 : (K + 1) ^ 3 ≤ 2 * K ^ 3 := by
      have hpow : K ^ 3 = K * (K * K) := by ring
      nlinarith
    calc
      (K + 1) ^ 3 ≤ 2 * K ^ 3 := hK3
      _ ≤ 2 * 2 ^ K := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (K + 1) := by ring

private lemma factorial_le_pow_self (m : ℕ) : Nat.factorial m ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : m ^ m ≤ (m + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ m) m
    exact Nat.mul_le_mul_left (m + 1) (ih.trans hpow)

private lemma seq_subexp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (seq n : ℝ) < (1 + ε) ^ n := by
  intro ε hε
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  rcases pow_unbounded_of_one_lt (2 : ℝ) h1 with ⟨r, hr_pow⟩
  let r' := max r 1
  have hr_le : (2 : ℝ) ≤ (1 + ε) ^ r' := by
    have hmono : (1 + ε) ^ r ≤ (1 + ε) ^ r' := pow_le_pow_right₀ h1.le (le_max_left r 1)
    exact (le_of_lt hr_pow).trans hmono
  let K₁ : ℕ := max 10 (16 * r')
  rw [eventually_atTop]
  refine ⟨2 ^ K₁, fun n hn => ?_⟩
  let K : ℕ := Nat.log 2 n
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK_ge : K₁ ≤ K := Nat.le_log_of_pow_le (by norm_num) hn
  have hK_pow_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt_pow : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hseq_eq := seq_eq_sum_of_lt_pow hn_lt_pow
  have hbit_le : ∀ m, bit n m ≤ 1 := fun m => Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num))
  have hsum_le : ∑ m ∈ Finset.range (K + 1), Nat.factorial m * bit n m ≤ Nat.factorial (K + 1) := by
    calc
      ∑ m ∈ Finset.range (K + 1), Nat.factorial m * bit n m
          ≤ ∑ m ∈ Finset.range (K + 1), Nat.factorial m := by
        refine Finset.sum_le_sum fun m _ => ?_
        simpa using Nat.mul_le_mul_left (Nat.factorial m) (hbit_le m)
      _ ≤ Nat.factorial (K + 1) := sum_factorial_le (K + 1)
  have hfac_bound : Nat.factorial (K + 1) ≤ 2 ^ ((K + 1) ^ 2) := by
    have h1' : Nat.factorial (K + 1) ≤ (K + 1) ^ (K + 1) := factorial_le_pow_self (K + 1)
    have h2' : (K + 1) ^ (K + 1) ≤ (2 ^ (K + 1)) ^ (K + 1) :=
      Nat.pow_le_pow_left Nat.lt_two_pow_self.le (K + 1)
    rw [← pow_mul, ← sq] at h2'
    exact h1'.trans h2'
  have hn_bound : n < 2 ^ ((K + 1) ^ 2) := by
    have hexp : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
    exact lt_of_lt_of_le hn_lt_pow (Nat.pow_le_pow_right (by norm_num) hexp)
  have hseq_lt : seq n < 2 ^ ((K + 1) ^ 2 + 1) := by
    rw [hseq_eq]
    calc
      n + ∑ m ∈ Finset.range (K + 1), Nat.factorial m * bit n m
          ≤ n + Nat.factorial (K + 1) := Nat.add_le_add_left hsum_le n
      _ < 2 ^ ((K + 1) ^ 2) + 2 ^ ((K + 1) ^ 2) := by omega
      _ = 2 ^ ((K + 1) ^ 2 + 1) := by ring
  have hK10 : 10 ≤ K := le_trans (le_max_left _ _) hK_ge
  have hKr : 16 * r' ≤ K := le_trans (le_max_right _ _) hK_ge
  have hr_mul_le : r' * ((K + 1) ^ 2 + 1) ≤ 2 ^ K := by
    have hK3 := cube_le_two_pow K hK10
    have hsq : (K + 1) ^ 2 + 1 ≤ 16 * K ^ 2 := by nlinarith
    have hmul : 16 * (r' * ((K + 1) ^ 2 + 1)) ≤ 16 * K ^ 3 := by
      calc
        16 * (r' * ((K + 1) ^ 2 + 1))
            = (16 * r') * ((K + 1) ^ 2 + 1) := by ring
        _ ≤ K * (16 * K ^ 2) := Nat.mul_le_mul hKr hsq
        _ = 16 * K ^ 3 := by ring
    have h_quad : r' * ((K + 1) ^ 2 + 1) ≤ K ^ 3 := Nat.le_of_mul_le_mul_left hmul (by norm_num)
    exact h_quad.trans hK3
  have h_real_lt : (seq n : ℝ) < (2 : ℝ) ^ ((K + 1) ^ 2 + 1) := by exact_mod_cast hseq_lt
  have h_pow_le : (2 : ℝ) ^ ((K + 1) ^ 2 + 1) ≤ (1 + ε) ^ n := by
    calc
      (2 : ℝ) ^ ((K + 1) ^ 2 + 1) ≤ ((1 + ε) ^ r') ^ ((K + 1) ^ 2 + 1) :=
        pow_le_pow_left₀ (by norm_num) hr_le _
      _ = (1 + ε) ^ (r' * ((K + 1) ^ 2 + 1)) := by rw [← pow_mul]
      _ ≤ (1 + ε) ^ n := pow_le_pow_right₀ h1.le (hr_mul_le.trans hK_pow_le)
  exact lt_of_lt_of_le h_real_lt h_pow_le

private lemma seq_periodic_mod_prime (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, seq (n + t) ≡ seq n [MOD p] := by
  let t : ℕ := p * 2 ^ p
  have ht_pos : 0 < t := Nat.mul_pos hp.pos (by positivity)
  refine ⟨t, ht_pos, fun n => ?_⟩
  let M : ℕ := max (n + t + 1) p
  have hnM : n < 2 ^ M :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hntM : n + t < 2 ^ M :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [seq_eq_sum_of_lt_pow hnM, seq_eq_sum_of_lt_pow hntM]
  have hpM : p ≤ M := le_max_right _ _
  rw [← Finset.sum_range_add_sum_Ico _ hpM, ← Finset.sum_range_add_sum_Ico _ hpM]
  have htail0 : p ∣ ∑ m ∈ Finset.Ico p M, Nat.factorial m * bit n m := by
    refine Finset.dvd_sum fun m hm => ?_
    have hm_ge : p ≤ m := (Finset.mem_Ico.1 hm).1
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hm_ge) _
  have htail1 : p ∣ ∑ m ∈ Finset.Ico p M, Nat.factorial m * bit (n + t) m := by
    refine Finset.dvd_sum fun m hm => ?_
    have hm_ge : p ≤ m := (Finset.mem_Ico.1 hm).1
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hm_ge) _
  have hbits : ∑ m ∈ Finset.range p, Nat.factorial m * bit (n + t) m =
      ∑ m ∈ Finset.range p, Nat.factorial m * bit n m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < p := Finset.mem_range.1 hm
    have hsplit : p = m + 1 + (p - m - 1) := by omega
    have hpow_split : 2 ^ p = 2 ^ m * (2 * 2 ^ (p - m - 1)) := by
      have hpow1 : 2 ^ p = 2 ^ (m + 1 + (p - m - 1)) := congrArg (2 ^ ·) hsplit
      rw [hpow1, pow_add, pow_add, pow_one]
      ring
    have ht_eq : t = 2 ^ m * (2 * (p * 2 ^ (p - m - 1))) := by
      calc
        t = p * 2 ^ p := rfl
        _ = p * (2 ^ m * (2 * 2 ^ (p - m - 1))) := by rw [hpow_split]
        _ = 2 ^ m * (2 * (p * 2 ^ (p - m - 1))) := by ring
    have hdiv : (n + t) / 2 ^ m = n / 2 ^ m + 2 * (p * 2 ^ (p - m - 1)) := by
      rw [ht_eq, Nat.add_mul_div_left _ _ (by positivity)]
    have hbit_eq : bit (n + t) m = bit n m := by
      simp [bit, hdiv]
    rw [hbit_eq]
  have hnt_mod : n + t ≡ n [MOD p] := by
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  have htail0_mod : ∑ m ∈ Finset.Ico p M, Nat.factorial m * bit n m ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.2 htail0
  have htail1_mod : ∑ m ∈ Finset.Ico p M, Nat.factorial m * bit (n + t) m ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.2 htail1
  calc
    n + t + (∑ m ∈ Finset.range p, Nat.factorial m * bit (n + t) m +
        ∑ m ∈ Finset.Ico p M, Nat.factorial m * bit (n + t) m)
        ≡ n + (∑ m ∈ Finset.range p, Nat.factorial m * bit n m + 0) [MOD p] := by
      rw [hbits]
      exact hnt_mod.add (Nat.ModEq.rfl.add htail1_mod)
    _ ≡ n + (∑ m ∈ Finset.range p, Nat.factorial m * bit n m +
        ∑ m ∈ Finset.Ico p M, Nat.factorial m * bit n m) [MOD p] := by
      exact Nat.ModEq.rfl.add (Nat.ModEq.rfl.add htail0_mod.symm)

end OMA.P_mo_212062

/-- Affirmative proof of `OMA.S_mo_212062.main` using binary-factorial weights. -/
theorem OMA.solution : type_of% @OMA.S_mo_212062.main :=
  ⟨OMA.P_mo_212062.seq, OMA.P_mo_212062.seq_strictMono, OMA.P_mo_212062.seq_superpoly,
    OMA.P_mo_212062.seq_subexp, 0, fun p _ hp => OMA.P_mo_212062.seq_periodic_mod_prime p hp⟩
