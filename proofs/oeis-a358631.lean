import OMAStatements.S_oeis_a358631

open scoped BigOperators
open OMA.S_oeis_a358631

namespace OeisA358631Proof

/-! ### Part 1: Basic properties of `wt`, `b1`, `b2`, `padicValNat`, and fuel independence -/

lemma mul_choose_succ (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      simp only [Nat.succ_eq_add_one]
      calc (n + 1 + 1) * (n + 1).choose (k + 1)
          = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by rw [h3]
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (k + 1) * (n + 1).choose (k + 1) + (k + 1 + 1) * (n + 1).choose (k + 1 + 1) +
            (n + 1).choose (k + 1) := by rw [h1, h2]
        _ = (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) := by ring

lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma wt_two_mul (n : ℕ) : wt (2 * n) = wt n := by
  by_cases hn : n = 0
  · simp [hn, wt]
  · simp only [wt]
    rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * n)]
    simp [Nat.mul_div_right _ (by omega : 0 < 2)]

lemma wt_two_mul_add_one (n : ℕ) : wt (2 * n + 1) = wt n + 1 := by
  simp only [wt]
  rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]
  simp [add_comm]

lemma wt_pow_two_mul (r m : ℕ) : wt (2 ^ r * m) = wt m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, wt_two_mul, ih]

lemma wt_add_pow_two {L A : ℕ} (hA : A < 2 ^ L) : wt (2 ^ L + A) = wt A + 1 := by
  induction L generalizing A with
  | zero =>
    have : A = 0 := by omega
    subst this; decide
  | succ L ih =>
    rcases Nat.even_or_odd A with ⟨q, hq'⟩ | ⟨q, hq'⟩
    · have hA2 : A = 2 * q := by omega
      have h1 : 2 ^ (L + 1) + A = 2 * (2 ^ L + q) := by rw [pow_succ']; omega
      rw [h1, hA2, wt_two_mul, wt_two_mul]
      have hq : q < 2 ^ L := by rw [pow_succ'] at hA; omega
      exact ih hq
    · have h1 : 2 ^ (L + 1) + A = 2 * (2 ^ L + q) + 1 := by rw [pow_succ']; omega
      rw [h1, hq', wt_two_mul_add_one, wt_two_mul_add_one]
      have hq : q < 2 ^ L := by rw [pow_succ'] at hA; omega
      have := ih hq
      omega

lemma wt_pow_two_sub_one (r : ℕ) : wt (2 ^ r - 1) = r := by
  induction r with
  | zero => simp [wt]
  | succ r ih =>
    have h1 : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [pow_succ']; omega
    rw [h1, wt_two_mul_add_one, ih]

lemma wt_eq_zero_iff (n : ℕ) : wt n = 0 ↔ n = 0 := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rfl
      · rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hn2 : n = 2 * q := by omega
          rw [hn2, wt_two_mul] at h
          have := ih q (by omega) h
          omega
        · rw [hq, wt_two_mul_add_one] at h
          omega
  · rintro rfl; exact wt_zero

lemma af_eq_of_ge : ∀ (f₁ f₂ n : ℕ), n + 1 ≤ f₁ → n + 1 ≤ f₂ → af f₁ n = af f₂ n := by
  intro f₁ f₂ n
  induction n using Nat.strong_induction_on generalizing f₁ f₂ with
  | h n ih =>
    intro hf₁ hf₂
    obtain ⟨g₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨g₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    simp only [af]
    split_ifs with h0 hodd
    · rfl
    · exact ih (n / 2) (by omega) g₁ g₂ (by omega) (by omega)
    · have hsub_le : n / 2 - 2 ^ padicValNat 2 (n / 2) ≤ n / 2 := Nat.sub_le _ _
      congr 1
      · exact ih (n / 2) (by omega) g₁ g₂ (by omega) (by omega)
      · exact ih (n / 2 - 2 ^ padicValNat 2 (n / 2)) (by omega) g₁ g₂ (by omega) (by omega)

lemma A347205_zero : A347205 0 = 1 := rfl

lemma A347205_two_mul_add_one (n : ℕ) : A347205 (2 * n + 1) = A347205 n := by
  unfold A347205
  simp only [af]
  have h1 : 2 * n + 1 ≠ 0 := by omega
  have h2 : (2 * n + 1) % 2 = 1 := by omega
  have h3 : (2 * n + 1) / 2 = n := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  exact af_eq_of_ge (2 * n + 1) (n + 1) n (by omega) (by omega)

lemma A347205_two_mul {n : ℕ} (hn : 0 < n) :
    A347205 (2 * n) = A347205 n + A347205 (n - 2 ^ padicValNat 2 n) := by
  unfold A347205
  simp only [af]
  have h1 : 2 * n ≠ 0 := by omega
  have h2 : (2 * n) % 2 ≠ 1 := by omega
  have h3 : (2 * n) / 2 = n := by omega
  have hsub_le : n - 2 ^ padicValNat 2 n ≤ n := Nat.sub_le _ _
  simp only [h1, h2, h3, ↓reduceIte]
  congr 1
  · exact af_eq_of_ge (2 * n) (n + 1) n (by omega) (by omega)
  · exact af_eq_of_ge (2 * n) (n - 2 ^ padicValNat 2 n + 1) (n - 2 ^ padicValNat 2 n)
      (by omega) (by omega)

/-- Core helper: `F n m = A347205 (2^m * (2*n + 1))`. -/
def F (n m : ℕ) : ℕ := A347205 (2 ^ m * (2 * n + 1))

lemma F_zero_right (n : ℕ) : F n 0 = A347205 n := by
  simp [F, A347205_two_mul_add_one]

lemma F_succ_right (n m : ℕ) : F n (m + 1) = F n m + A347205 (2 ^ (m + 1) * n) := by
  unfold F
  conv_lhs => rw [pow_succ', mul_assoc]
  have hpos : 0 < 2 ^ m * (2 * n + 1) := by positivity
  rw [A347205_two_mul hpos]
  congr 1
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 (2 ^ m * (2 * n + 1)) = m := by
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * n + 1), add_zero]
  rw [hv]
  have hsub : 2 ^ m * (2 * n + 1) - 2 ^ m = 2 ^ (m + 1) * n := by
    have h1 : 2 ^ m * (2 * n + 1) = 2 ^ (m + 1) * n + 2 ^ m := by rw [pow_succ']; ring
    rw [h1, Nat.add_sub_cancel]
  rw [hsub]

lemma F_zero_left (m : ℕ) : F 0 m = m + 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [F_succ_right, ih, mul_zero, A347205_zero]

lemma F_pow_two_mul_odd (r s m : ℕ) :
    F (2 ^ r * (2 * s + 1)) m = ∑ j ∈ Finset.range (m + 1), F s (j + r) := by
  induction m with
  | zero =>
    rw [F_zero_right, Finset.range_one, Finset.sum_singleton, zero_add]
    rfl
  | succ m ih =>
    rw [F_succ_right, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    unfold F
    congr 1
    rw [← mul_assoc, ← pow_add]

/-! ### Part 2: Exact binary characterization of `b1` and `b2` -/

lemma log_two_add_lt {L A : ℕ} (hA : A < 2 ^ L) : Nat.log 2 (2 ^ L + A) = L := by
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity) (by
      rw [pow_succ']; omega))
  · exact Nat.le_log_of_pow_le (by omega) (by omega)

lemma b1_eq_of_decomp {L A : ℕ} (hA : A < 2 ^ L) :
    b1 (2 ^ L + A) = if 0 < A then Nat.log 2 A + 1 else 0 := by
  unfold b1
  rw [log_two_add_lt hA]
  have hpos : 0 < 2 ^ L + A := by positivity
  have hsub : 2 ^ L + A - 2 ^ L = A := by omega
  simp [hpos, hsub]

lemma b2_eq_self_of_all_ones (L : ℕ) : b2 (2 ^ (L + 1) - 1) = 2 ^ (L + 1) - 1 := by
  unfold b2
  have hpos : 0 < 2 ^ (L + 1) - 1 := by
    have : 2 ≤ 2 ^ (L + 1) := by
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [pow_succ']; omega
    omega
  have hlog : Nat.log 2 (2 ^ (L + 1) - 1) = L := by
    have h1 : 2 ^ (L + 1) - 1 = 2 ^ L + (2 ^ L - 1) := by
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [pow_succ']; omega
    rw [h1]
    exact log_two_add_lt (by have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega)
  rw [if_pos hpos, hlog]
  have h3 : 3 * 2 ^ L - (2 ^ (L + 1) - 1) - 1 = 2 ^ L := by
    have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega
  rw [h3]
  have hb1 : b1 (2 ^ L) = 0 := by
    have := b1_eq_of_decomp (L := L) (A := 0) (by positivity)
    simpa using this
  simp [hb1]

lemma b2_eq_add_pow_of_lt {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ (Nat.log 2 n + 1) - 1) :
    b2 n = n + 2 ^ Nat.log 2 (2 ^ (Nat.log 2 n + 1) - 1 - n) := by
  set L := Nat.log 2 n
  have hge : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  set M := 2 ^ (L + 1) - 1 - n
  have hMpos : 0 < M := by omega
  have hMlt : M < 2 ^ L := by
    have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    omega
  have h3 : 3 * 2 ^ L - n - 1 = 2 ^ L + M := by
    have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    omega
  unfold b2
  rw [if_pos hn, h3, b1_eq_of_decomp hMlt, if_pos hMpos]
  simp

lemma b2_lt_pow_succ {n : ℕ} (hn : 0 < n) : b2 n < 2 ^ (Nat.log 2 n + 1) := by
  set L := Nat.log 2 n
  have hlt_all : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) n
  by_cases heq : n = 2 ^ (L + 1) - 1
  · rw [heq, b2_eq_self_of_all_ones]
    have : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
    omega
  · have hlt : n < 2 ^ (L + 1) - 1 := by omega
    rw [b2_eq_add_pow_of_lt hn hlt]
    have hMpos : 0 < 2 ^ (L + 1) - 1 - n := by omega
    have hle := Nat.pow_log_le_self 2 (by omega : 2 ^ (L + 1) - 1 - n ≠ 0)
    have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
    dsimp [L] at *
    omega

lemma b2_lt_of_sub {n : ℕ} (hn : 0 < n) : b2 (n - 2 ^ Nat.log 2 n) < n := by
  set L := Nat.log 2 n
  set A := n - 2 ^ L
  have hge : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hAlt : A < 2 ^ L := by
    have h : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    rw [pow_succ'] at h
    omega
  by_cases hA0 : A = 0
  · simp [hA0, b2, hn]
  · have hApos : 0 < A := by omega
    have hlogA : Nat.log 2 A < L := Nat.log_lt_of_lt_pow hA0 hAlt
    have h1 := b2_lt_pow_succ hApos
    have h2 : 2 ^ (Nat.log 2 A + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    omega

lemma b2_pow_two {K : ℕ} (hK : 1 ≤ K) : b2 (2 ^ K) = 2 ^ K + 2 ^ (K - 1) := by
  have hpos : 0 < 2 ^ K := by positivity
  have hlog : Nat.log 2 (2 ^ K) = K := Nat.log_pow (by omega) K
  have hlt : 2 ^ K < 2 ^ (K + 1) - 1 := by
    have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    have : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    omega
  rw [b2_eq_add_pow_of_lt hpos (by rw [hlog]; exact hlt), hlog]
  have hsub : 2 ^ (K + 1) - 1 - 2 ^ K = 2 ^ K - 1 := by
    have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    omega
  rw [hsub]
  have hlog2 : Nat.log 2 (2 ^ K - 1) = K - 1 := by
    obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    have h1 : 2 ^ (K' + 1) - 1 = 2 ^ K' + (2 ^ K' - 1) := by
      have : 1 ≤ 2 ^ K' := Nat.one_le_two_pow
      rw [pow_succ']; omega
    rw [h1]
    have := log_two_add_lt (L := K') (A := 2 ^ K' - 1) (by have : 1 ≤ 2 ^ K' := Nat.one_le_two_pow; omega)
    simpa using this
  rw [hlog2]

lemma log_two_mul_odd (r s : ℕ) (hs : 0 < s) :
    Nat.log 2 (2 ^ r * (2 * s + 1)) = r + 1 + Nat.log 2 s := by
  have h1 : 2 ^ r * (2 * s + 1) = 2 ^ (r + 1) * s + 2 ^ r := by rw [pow_succ']; ring
  apply le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply Nat.log_lt_of_lt_pow (by positivity)
    have hs_lt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) s
    have h2 : 2 ^ (r + 1 + Nat.log 2 s + 1) = 2 ^ (r + 1) * 2 ^ (Nat.log 2 s + 1) := by
      rw [← pow_add]; ring_nf
    rw [h1, h2]
    have hrpos : 0 < 2 ^ r := by positivity
    have h3 : 2 ^ r < 2 ^ (r + 1) := by rw [pow_succ']; omega
    have hmul : 2 ^ (r + 1) * (s + 1) ≤ 2 ^ (r + 1) * 2 ^ (Nat.log 2 s + 1) :=
      Nat.mul_le_mul_left _ hs_lt
    linarith [show 2 ^ (r + 1) * (s + 1) = 2 ^ (r + 1) * s + 2 ^ (r + 1) by ring]
  · apply Nat.le_log_of_pow_le (by omega)
    have hs_ge := Nat.pow_log_le_self 2 (by omega : s ≠ 0)
    have h2 : 2 ^ (r + 1 + Nat.log 2 s) = 2 ^ (r + 1) * 2 ^ Nat.log 2 s := by rw [pow_add]
    rw [h1, h2]
    have hmul : 2 ^ (r + 1) * 2 ^ Nat.log 2 s ≤ 2 ^ (r + 1) * s := Nat.mul_le_mul_left _ hs_ge
    exact le_trans hmul (Nat.le_add_right _ _)

lemma b2_pow_two_mul_odd_of_lt {r s : ℕ} (hs : 0 < s) (hlt : s < 2 ^ (Nat.log 2 s + 1) - 1) :
    b2 (2 ^ r * (2 * s + 1)) = 2 ^ r * (2 * b2 s + 1) := by
  set n := 2 ^ r * (2 * s + 1)
  have hn : 0 < n := by positivity
  have hlog : Nat.log 2 n = r + 1 + Nat.log 2 s := log_two_mul_odd r s hs
  set Ms := 2 ^ (Nat.log 2 s + 1) - 1 - s
  have hMs_pos : 0 < Ms := by omega
  have hMn : 2 ^ (Nat.log 2 n + 1) - 1 - n = 2 ^ (r + 1) * Ms + (2 ^ r - 1) := by
    rw [hlog]
    have hpow : 2 ^ (r + 1 + Nat.log 2 s + 1) = 2 ^ (r + 1) * 2 ^ (Nat.log 2 s + 1) := by
      rw [← pow_add]; ring_nf
    have hpow2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (Nat.log 2 s + 1) := Nat.one_le_two_pow
    have hMs_eq : s + 1 + Ms = 2 ^ (Nat.log 2 s + 1) := by omega
    have hadd : n + (2 ^ (r + 1) * Ms + (2 ^ r - 1)) + 1 = 2 ^ (r + 1 + Nat.log 2 s + 1) := by
      rw [hpow, ← hMs_eq]
      dsimp [n]
      rw [hpow2]
      zify [h1]; ring
    omega
  have hlt_n : n < 2 ^ (Nat.log 2 n + 1) - 1 := by
    have : 0 < 2 ^ (r + 1) * Ms + (2 ^ r - 1) := by positivity
    omega
  rw [b2_eq_add_pow_of_lt hn hlt_n, b2_eq_add_pow_of_lt hs hlt, hMn]
  have hlogM : Nat.log 2 (2 ^ (r + 1) * Ms + (2 ^ r - 1)) = r + 1 + Nat.log 2 Ms := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.log_lt_of_lt_pow (by positivity)
      have hMs_lt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) Ms
      have hpow : 2 ^ (r + 1 + Nat.log 2 Ms + 1) = 2 ^ (r + 1) * 2 ^ (Nat.log 2 Ms + 1) := by
        rw [← pow_add]; ring_nf
      rw [hpow]
      have h1 : 2 ^ r - 1 < 2 ^ (r + 1) := by
        rw [pow_succ']; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
      have hmul : 2 ^ (r + 1) * (Ms + 1) ≤ 2 ^ (r + 1) * 2 ^ (Nat.log 2 Ms + 1) :=
        Nat.mul_le_mul_left _ hMs_lt
      linarith [show 2 ^ (r + 1) * (Ms + 1) = 2 ^ (r + 1) * Ms + 2 ^ (r + 1) by ring]
    · apply Nat.le_log_of_pow_le (by omega)
      have hMs_ge := Nat.pow_log_le_self 2 (by omega : Ms ≠ 0)
      rw [pow_add]
      have hmul : 2 ^ (r + 1) * 2 ^ Nat.log 2 Ms ≤ 2 ^ (r + 1) * Ms := Nat.mul_le_mul_left _ hMs_ge
      omega
  rw [hlogM, pow_add, pow_succ']
  dsimp [n]
  ring

lemma b2_pow_two_mul_all_ones {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    b2 (2 ^ r * (2 ^ (t + 1) - 1)) = 2 ^ (r - 1) * (2 ^ (t + 2) - 1) := by
  have h1 : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by
    have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have hs_pos : 0 < 2 ^ t - 1 := by
    have : 2 ≤ 2 ^ t := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
    omega
  have hlog_s : Nat.log 2 (2 ^ t - 1) = t - 1 := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have : 2 ^ (t' + 1) - 1 = 2 ^ t' + (2 ^ t' - 1) := by
      have : 1 ≤ 2 ^ t' := Nat.one_le_two_pow; rw [pow_succ']; omega
    rw [this]
    simpa using log_two_add_lt (L := t') (A := 2 ^ t' - 1)
      (by have : 1 ≤ 2 ^ t' := Nat.one_le_two_pow; omega)
  set n := 2 ^ r * (2 ^ (t + 1) - 1)
  have hn : 0 < n := by
    have : 0 < 2 ^ (t + 1) - 1 := by omega
    positivity
  have hlog_n : Nat.log 2 n = r + t := by
    dsimp [n]; rw [h1, log_two_mul_odd r (2 ^ t - 1) hs_pos, hlog_s]; omega
  have hsub : 2 ^ (Nat.log 2 n + 1) - 1 - n = 2 ^ r - 1 := by
    rw [hlog_n]
    have hpow : 2 ^ (r + t + 1) = 2 ^ r * 2 ^ (t + 1) := by rw [← pow_add]; ring_nf
    have h1' : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    have h2' : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hle : 2 ^ r ≤ 2 ^ (r + t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [n]
    rw [Nat.mul_sub, mul_one, ← hpow]
    omega
  have hlt_n : n < 2 ^ (Nat.log 2 n + 1) - 1 := by
    have : 2 ≤ 2 ^ r := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  rw [b2_eq_add_pow_of_lt hn hlt_n, hsub]
  have hlog_r : Nat.log 2 (2 ^ r - 1) = r - 1 := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have : 2 ^ (r' + 1) - 1 = 2 ^ r' + (2 ^ r' - 1) := by
      have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow; rw [pow_succ']; omega
    rw [this]
    simpa using log_two_add_lt (L := r') (A := 2 ^ r' - 1)
      (by have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow; omega)
  rw [hlog_r]
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  dsimp [n]
  rw [hr']
  have hle1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
  have hle2 : 1 ≤ 2 ^ (t + 2) := Nat.one_le_two_pow
  have hpow1 : 2 ^ (r' + 1) = 2 * 2 ^ r' := by rw [pow_succ']
  have hpow2 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ']
  simp only [Nat.succ_sub_one]
  zify [hle1, hle2]
  rw [show r'.succ = r' + 1 from rfl, pow_succ', pow_succ']
  ring

lemma wt_b2_of_lt : ∀ {n : ℕ}, 0 < n → n < 2 ^ (Nat.log 2 n + 1) - 1 → wt (b2 n) = wt n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hlt
    set r := padicValNat 2 n
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : 2 ^ r ∣ n)
    have hu_odd : u % 2 = 1 := by
      by_contra h
      have h2u : 2 ∣ u := by omega
      obtain ⟨v, rfl⟩ := h2u
      have hdv : 2 ^ (r + 1) ∣ n := ⟨v, by rw [hu, pow_succ']; ring⟩
      have := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mp hdv
      omega
    set s := u / 2
    have hn_eq : n = 2 ^ r * (2 * s + 1) := by rw [hu]; congr 1; omega
    by_cases hs0 : s = 0
    · have hn_pow : n = 2 ^ r := by simp [hn_eq, hs0]
      have hr1 : 1 ≤ r := by
        by_contra h
        have hr0 : r = 0 := by omega
        rw [hn_pow, hr0] at hlt; norm_num at hlt
      rw [hn_pow, b2_pow_two hr1]
      have hlt_r : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [wt_add_pow_two hlt_r]
      have hw1 : wt (2 ^ (r - 1)) = 1 := by rw [← mul_one (2 ^ (r - 1)), wt_pow_two_mul]; decide
      have hw2 : wt (2 ^ r) = 1 := by rw [← mul_one (2 ^ r), wt_pow_two_mul]; decide
      rw [hw1, hw2]
    · have hs_pos : 0 < s := by omega
      have hlog_n : Nat.log 2 n = r + 1 + Nat.log 2 s := by
        rw [hn_eq]; exact log_two_mul_odd r s hs_pos
      by_cases hs_all : s = 2 ^ (Nat.log 2 s + 1) - 1
      · set t := Nat.log 2 s + 1
        have ht1 : 1 ≤ t := by omega
        have hn_form : n = 2 ^ r * (2 ^ (t + 1) - 1) := by
          rw [hn_eq, hs_all]
          congr 1
          have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          have hpt : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
          omega
        have hr1 : 1 ≤ r := by
          by_contra h
          have hr0 : r = 0 := by omega
          have hlog_eq : Nat.log 2 n = t := by omega
          rw [hlog_eq, hn_form, hr0, pow_zero, one_mul] at hlt
          omega
        rw [hn_form, b2_pow_two_mul_all_ones hr1 ht1, wt_pow_two_mul, wt_pow_two_mul,
          wt_pow_two_sub_one, wt_pow_two_sub_one]
      · have hs_lt : s < 2 ^ (Nat.log 2 s + 1) - 1 := by
          have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) s
          omega
        rw [hn_eq, b2_pow_two_mul_odd_of_lt hs_pos hs_lt, wt_pow_two_mul, wt_pow_two_mul,
          wt_two_mul_add_one, wt_two_mul_add_one]
        have hs_lt_n : s < n := by
          rw [hn_eq]
          have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          nlinarith
        rw [ih s hs_lt_n hs_pos hs_lt]

/-! ### Part 3: Fuel independence and polynomial recurrence for `P` and `Q` -/

lemma Pf_eq_of_ge : ∀ (n f₁ f₂ k : ℕ), n + 1 ≤ f₁ → n + 1 ≤ f₂ → Pf f₁ n k = Pf f₂ n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f₁ f₂ k hf₁ hf₂
    obtain ⟨g₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨g₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    simp only [Pf]
    by_cases h0 : n = 0 ∨ k = 1
    · simp [h0]
    · rw [if_neg h0, if_neg h0]
      have hn : 0 < n := by omega
      have hAlt : n - 2 ^ Nat.log 2 n < n := by
        have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        have : 0 < 2 ^ Nat.log 2 n := by positivity
        omega
      have hb2lt : b2 (n - 2 ^ Nat.log 2 n) < n := b2_lt_of_sub hn
      rw [ih (n - 2 ^ Nat.log 2 n) hAlt g₁ g₂ (k - 1) (by omega) (by omega),
          ih (b2 (n - 2 ^ Nat.log 2 n)) hb2lt g₁ g₂ k (by omega) (by omega)]

lemma P_zero (k : ℕ) : P 0 k = if k < 3 then 1 else 0 := by
  simp [P, Pf]

lemma P_one_right (n : ℕ) : P n 1 = 1 := by
  unfold P
  simp only [Pf]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, Nat.pos_of_ne_zero hn]

lemma P_rec {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    P n k = (wt (n - 2 ^ Nat.log 2 n) + 2) * P (n - 2 ^ Nat.log 2 n) (k - 1) *
      (Nat.log 2 n - b1 n + 1) + P (b2 (n - 2 ^ Nat.log 2 n)) k := by
  conv_lhs => unfold P; simp only [Pf]
  have hcond : ¬ (n = 0 ∨ k = 1) := by omega
  rw [if_neg hcond]
  have hAlt : n - 2 ^ Nat.log 2 n < n := by
    have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have : 0 < 2 ^ Nat.log 2 n := by positivity
    omega
  have hb2lt : b2 (n - 2 ^ Nat.log 2 n) < n := b2_lt_of_sub hn
  rw [Pf_eq_of_ge (n - 2 ^ Nat.log 2 n) n (n - 2 ^ Nat.log 2 n + 1) (k - 1) (by omega) (by omega),
      Pf_eq_of_ge (b2 (n - 2 ^ Nat.log 2 n)) n (b2 (n - 2 ^ Nat.log 2 n) + 1) k (by omega) (by omega)]
  rfl

lemma P_eq_zero_of_ge : ∀ (n k : ℕ), wt n + 3 ≤ k → P n k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk
    by_cases hn0 : n = 0
    · subst hn0; rw [P_zero]; simp [wt_zero] at hk ⊢; omega
    · have hn : 0 < n := by omega
      have hk2 : 2 ≤ k := by omega
      rw [P_rec hn hk2]
      set L := Nat.log 2 n
      set A := n - 2 ^ L
      have hge : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
      have hposL : 0 < 2 ^ L := by positivity
      have hAlt : A < 2 ^ L := by
        have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
        rw [pow_succ'] at hlt
        omega
      have hwt_n : wt n = wt A + 1 := by
        have : n = 2 ^ L + A := by omega
        rw [this, wt_add_pow_two hAlt]
      have hPA : P A (k - 1) = 0 := ih A (by omega) (k - 1) (by omega)
      have hb2_lt : b2 A < n := b2_lt_of_sub hn
      have hPb2 : P (b2 A) k = 0 := by
        apply ih (b2 A) hb2_lt k
        by_cases hA0 : A = 0
        · simp [hA0, b2, wt_zero]; omega
        · have hApos : 0 < A := by omega
          by_cases hAall : A = 2 ^ (Nat.log 2 A + 1) - 1
          · rw [hAall, b2_eq_self_of_all_ones, ← hAall]; omega
          · have hAlt2 : A < 2 ^ (Nat.log 2 A + 1) - 1 := by
              have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) A
              omega
            rw [wt_b2_of_lt hApos hAlt2]; omega
      simp [hPA, hPb2]

/-- The row polynomial `Q n x = ∑_{i=1}^{wt n + 2} T(n, i) * x^{i - 1}` over `ℤ`. -/
def Q (n : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (wt n + 2), x ^ (i - 1) * (T n i : ℤ)

lemma Q_eq_P_sum (n : ℕ) (x : ℤ) :
    Q n x = ∑ j ∈ Finset.Icc 1 (wt n + 2), x ^ (wt n + 2 - j) * (P n j : ℤ) := by
  unfold Q T
  refine Finset.sum_bij (fun i _ => wt n + 3 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨wt n + 3 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    congr 1; congr 1; omega

lemma Q_zero (x : ℤ) : Q 0 x = x + 1 := by
  rw [Q_eq_P_sum, wt_zero]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [P_zero]

lemma Q_pow_two (L : ℕ) (x : ℤ) : Q (2 ^ L) x = (x + 1) * (x + 2 * (L : ℤ) + 2) := by
  have hwt : wt (2 ^ L) = 1 := by rw [← mul_one (2 ^ L), wt_pow_two_mul]; decide
  rw [Q_eq_P_sum, hwt]
  have hIcc : Finset.Icc 1 (1 + 2) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hlog : Nat.log 2 (2 ^ L) = L := Nat.log_pow (by omega) L
  have hb1 : b1 (2 ^ L) = 0 := by
    have := b1_eq_of_decomp (L := L) (A := 0) (by positivity)
    simpa using this
  have hP1 : P (2 ^ L) 1 = 1 := P_one_right (2 ^ L)
  have hP2 : P (2 ^ L) 2 = 2 * L + 3 := by
    rw [P_rec (by positivity) (by omega), hlog, Nat.sub_self, hb1, wt_zero, b2]
    simp [P_zero]; ring
  have hP3 : P (2 ^ L) 3 = 2 * L + 2 := by
    rw [P_rec (by positivity) (by omega), hlog, Nat.sub_self, hb1, wt_zero, b2]
    simp [P_zero]; ring
  rw [hP1, hP2, hP3]
  push_cast
  ring

lemma Q_rec_all_ones {L r : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (x : ℤ) :
    Q (2 ^ L + (2 ^ r - 1)) x =
      (x + ((r : ℤ) + 2) * ((L : ℤ) - (r : ℤ) + 1)) * Q (2 ^ r - 1) x := by
  set A := 2 ^ r - 1
  set n := 2 ^ L + A
  have hApos : 0 < A := by
    have : 2 ≤ 2 ^ r := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  have hAlt : A < 2 ^ L := by
    have : 2 ^ r ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hrL
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  have hlog_n : Nat.log 2 n = L := log_two_add_lt hAlt
  have hlog_A : Nat.log 2 A = r - 1 := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have : 2 ^ (r' + 1) - 1 = 2 ^ r' + (2 ^ r' - 1) := by
      have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow; rw [pow_succ']; omega
    dsimp [A]; rw [this]
    simpa using log_two_add_lt (L := r') (A := 2 ^ r' - 1)
      (by have : 1 ≤ 2 ^ r' := Nat.one_le_two_pow; omega)
  have hb1 : b1 n = r := by
    dsimp [n]; rw [b1_eq_of_decomp hAlt, if_pos hApos, hlog_A]; omega
  have hb2 : b2 A = A := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact b2_eq_self_of_all_ones r'
  have hwt_A : wt A = r := wt_pow_two_sub_one r
  have hwt_n : wt n = r + 1 := by rw [wt_add_pow_two hAlt, hwt_A]
  have hd_cast : ((L - r : ℕ) : ℤ) = (L : ℤ) - (r : ℤ) := by omega
  rw [Q_eq_P_sum n x, Q_eq_P_sum A x, hwt_n, hwt_A]
  have hsplit : Finset.Icc 1 (r + 1 + 2) = insert 1 (Finset.Icc 2 (r + 3)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hP1n : P n 1 = 1 := P_one_right n
  have hP1A : P A 1 = 1 := P_one_right A
  rw [hP1n, Nat.cast_one]
  have hsum_rec : ∑ j ∈ Finset.Icc 2 (r + 3), x ^ (r + 1 + 2 - j) * (P n j : ℤ) =
      ∑ j ∈ Finset.Icc 2 (r + 3),
        (x ^ (r + 3 - j) * (((r + 2) * (L - r + 1) : ℕ) : ℤ) * (P A (j - 1) : ℤ) +
         x ^ (r + 3 - j) * (P A j : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [P_rec (by positivity) hj2, hlog_n]
    have hsub : n - 2 ^ L = A := by omega
    rw [hsub, hb1, hb2, hwt_A]
    push_cast; ring
  rw [hsum_rec, Finset.sum_add_distrib]
  have hS1 : ∑ j ∈ Finset.Icc 2 (r + 3),
      x ^ (r + 3 - j) * (((r + 2) * (L - r + 1) : ℕ) : ℤ) * (P A (j - 1) : ℤ) =
      ((r : ℤ) + 2) * ((L : ℤ) - (r : ℤ) + 1) *
        ∑ j ∈ Finset.Icc 1 (r + 2), x ^ (r + 2 - j) * (P A j : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hexp : r + 3 - j = r + 2 - (j - 1) := by omega
      rw [hexp]; push_cast; rw [hd_cast]; ring
  have hS2 : x ^ (r + 1 + 2 - 1) * (1 : ℤ) +
      ∑ j ∈ Finset.Icc 2 (r + 3), x ^ (r + 3 - j) * (P A j : ℤ) =
      x * ∑ j ∈ Finset.Icc 1 (r + 2), x ^ (r + 2 - j) * (P A j : ℤ) := by
    have hIcc_last : Finset.Icc 2 (r + 3) = insert (r + 3) (Finset.Icc 2 (r + 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_last, Finset.sum_insert (by simp)]
    have hP0 : P A (r + 3) = 0 := P_eq_zero_of_ge A (r + 3) (by omega)
    rw [hP0, Nat.cast_zero, mul_zero, zero_add]
    have hIcc_first : Finset.Icc 1 (r + 2) = insert 1 (Finset.Icc 2 (r + 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_first, Finset.sum_insert (by simp), hP1A, Nat.cast_one, mul_one, mul_add,
      Finset.mul_sum]
    congr 1
    · have : r + 1 + 2 - 1 = (r + 2 - 1) + 1 := by omega
      rw [this, pow_succ']; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ r + 2 := (Finset.mem_Icc.mp hj).2
      have : r + 3 - j = (r + 2 - j) + 1 := by omega
      rw [this, pow_succ']; ring
  rw [hS1]
  linarith [hS2]

lemma Q_rec_not_all_ones {L A : ℕ} (hApos : 0 < A) (hAlt : A < 2 ^ L)
    (hA_not_all : A < 2 ^ (Nat.log 2 A + 1) - 1) (x : ℤ) :
    Q (2 ^ L + A) x =
      ((wt A : ℤ) + 2) * ((L : ℤ) - (Nat.log 2 A : ℤ)) * Q A x + Q (b2 A) x := by
  set n := 2 ^ L + A
  have hlog_n : Nat.log 2 n = L := log_two_add_lt hAlt
  have hlogA_lt : Nat.log 2 A < L := Nat.log_lt_of_lt_pow (by omega) hAlt
  have hb1 : b1 n = Nat.log 2 A + 1 := by
    dsimp [n]; rw [b1_eq_of_decomp hAlt, if_pos hApos]
  have hwt_n : wt n = wt A + 1 := wt_add_pow_two hAlt
  have hwt_b2 : wt (b2 A) = wt A + 1 := wt_b2_of_lt hApos hA_not_all
  have hd_cast : ((L - (Nat.log 2 A + 1) : ℕ) : ℤ) = (L : ℤ) - (Nat.log 2 A : ℤ) - 1 := by omega
  rw [Q_eq_P_sum n x, Q_eq_P_sum A x, Q_eq_P_sum (b2 A) x, hwt_n, hwt_b2]
  have hsplit : Finset.Icc 1 (wt A + 1 + 2) = insert 1 (Finset.Icc 2 (wt A + 3)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  rw [P_one_right n, P_one_right (b2 A)]
  have hsum_rec : ∑ j ∈ Finset.Icc 2 (wt A + 3), x ^ (wt A + 1 + 2 - j) * (P n j : ℤ) =
      ∑ j ∈ Finset.Icc 2 (wt A + 3),
        (x ^ (wt A + 3 - j) * (((wt A + 2) * (L - (Nat.log 2 A + 1) + 1) : ℕ) : ℤ) * (P A (j - 1) : ℤ) +
         x ^ (wt A + 3 - j) * (P (b2 A) j : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [P_rec (by positivity) hj2, hlog_n]
    have hsub : n - 2 ^ L = A := by omega
    rw [hsub, hb1]
    push_cast; ring
  rw [hsum_rec, Finset.sum_add_distrib]
  have hS1 : ∑ j ∈ Finset.Icc 2 (wt A + 3),
      x ^ (wt A + 3 - j) * (((wt A + 2) * (L - (Nat.log 2 A + 1) + 1) : ℕ) : ℤ) * (P A (j - 1) : ℤ) =
      ((wt A : ℤ) + 2) * ((L : ℤ) - (Nat.log 2 A : ℤ)) *
        ∑ j ∈ Finset.Icc 1 (wt A + 2), x ^ (wt A + 2 - j) * (P A j : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hexp : wt A + 3 - j = wt A + 2 - (j - 1) := by omega
      rw [hexp]; push_cast; rw [hd_cast]; ring
  rw [hS1]
  have hS2 : ∑ j ∈ Finset.Icc 2 (wt A + 3), x ^ (wt A + 3 - j) * (P (b2 A) j : ℤ) =
      ∑ j ∈ Finset.Icc 2 (wt A + 3), x ^ (wt A + 1 + 2 - j) * (P (b2 A) j : ℤ) := by
    refine Finset.sum_congr rfl fun j _ => rfl
  rw [hS2]
  ring

/-! ### Part 4: Conjunct 2 (`Q n (-1) = 0`) -/

lemma Q_neg_one (n : ℕ) : Q n (-1) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [Q_zero]; norm_num
    · set L := Nat.log 2 n
      set A := n - 2 ^ L
      have hge : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
      have hposL : 0 < 2 ^ L := by positivity
      have hAlt : A < 2 ^ L := by
        have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
        rw [pow_succ'] at hlt
        omega
      have hn_eq : n = 2 ^ L + A := by omega
      by_cases hA0 : A = 0
      · rw [hn_eq, hA0, add_zero, Q_pow_two]; ring
      · have hApos : 0 < A := by omega
        by_cases hAall : A = 2 ^ (Nat.log 2 A + 1) - 1
        · set r := Nat.log 2 A + 1
          have hr1 : 1 ≤ r := by omega
          have hrL : r ≤ L := Nat.log_lt_of_lt_pow hA0 hAlt
          rw [hn_eq, hAall, Q_rec_all_ones hr1 hrL (-1), ← hAall, ih A (by omega), mul_zero]
        · have hA_not_all : A < 2 ^ (Nat.log 2 A + 1) - 1 := by
            have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) A
            omega
          have hb2lt : b2 A < n := b2_lt_of_sub (by omega)
          rw [hn_eq, Q_rec_not_all_ones hApos hAlt hA_not_all (-1),
            ih A (by omega), ih (b2 A) hb2lt]
          ring

lemma conjunct2 (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (wt n + 2), (-1 : ℤ) ^ k * (T n k : ℤ) = 0 := by
  have h := Q_neg_one n
  unfold Q at h
  have hneg : ∑ k ∈ Finset.Icc 1 (wt n + 2), (-1 : ℤ) ^ k * (T n k : ℤ) =
      - ∑ k ∈ Finset.Icc 1 (wt n + 2), (-1 : ℤ) ^ (k - 1) * (T n k : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : (-1 : ℤ) ^ k = - (-1 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      ring
    rw [hpow]; ring
  rw [hneg, h, neg_zero]

/-! ### Part 5: Hockey-stick and the exact recurrence for `F n m` (proving Conjuncts 4 & 1) -/

lemma sum_choose_hockey (k m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Nat.choose (j + k) k = Nat.choose (m + k + 1) (k + 1) := by
  induction m with
  | zero => simp [Nat.choose_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 1 + k + 1 = (m + k + 1) + 1 := by omega
    have h2 : m + 1 + k = m + k + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (m + k + 1) k]
    simp only [Nat.succ_eq_add_one]
    omega

lemma F_pow_two_sub_one (r m : ℕ) :
    F (2 ^ r - 1) m = Nat.choose (m + r + 1) (r + 1) := by
  induction r generalizing m with
  | zero =>
    simp [F_zero_left]
  | succ r ih =>
    have h1 : 2 ^ (r + 1) - 1 = 2 ^ 0 * (2 * (2 ^ r - 1) + 1) := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [pow_zero, one_mul, pow_succ']; omega
    rw [h1, F_pow_two_mul_odd]
    simp only [add_zero, ih]
    exact sum_choose_hockey (r + 1) m

lemma F_pow_two (L m : ℕ) :
    2 * F (2 ^ L) m = (m + 1) * (m + 2 * L + 2) := by
  have h1 : 2 ^ L = 2 ^ L * (2 * 0 + 1) := by ring
  rw [h1, F_pow_two_mul_odd]
  induction m with
  | zero => simp [F_zero_left]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, F_zero_left]
    ring

lemma F_pow_two_add_all_ones {L r : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (m : ℕ) :
    F (2 ^ L + (2 ^ r - 1)) m =
      Nat.choose (m + r + 2) (r + 2) + (L - r) * Nat.choose (m + r + 1) (r + 1) := by
  induction r generalizing L m with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have h1 : 2 ^ L + (2 ^ 1 - 1) = 2 ^ 0 * (2 * (2 ^ (L - 1)) + 1) := by
        obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
        rw [pow_zero, one_mul, pow_succ']; simp
      rw [h1, F_pow_two_mul_odd]
      have h2 : ∀ j, 2 * F (2 ^ (L - 1)) j =
          2 * (Nat.choose (j + 2) 2 + (L - 1) * Nat.choose (j + 1) 1) := by
        intro j
        rw [F_pow_two (L - 1) j, Nat.choose_two_right, Nat.choose_one_right]
        have hdiv : 2 ∣ (j + 2) * (j + 1) := by
          rcases Nat.even_or_odd j with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
          · exact ⟨(2 * q + 3) * (q + 1), by ring⟩
        have hmul : 2 * ((j + 2) * (j + 2 - 1) / 2) = (j + 2) * (j + 1) := by
          have : j + 2 - 1 = j + 1 := by omega
          rw [this]; exact Nat.mul_div_cancel' hdiv
        have hL1 : 1 ≤ L := hrL
        zify [hL1] at *
        linarith
      have hsum : ∑ j ∈ Finset.range (m + 1), F (2 ^ (L - 1)) (j + 0) =
          ∑ j ∈ Finset.range (m + 1), (Nat.choose (j + 2) 2 + (L - 1) * Nat.choose (j + 1) 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_zero]
        have := h2 j
        omega
      rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_choose_hockey 2 m,
        sum_choose_hockey 1 m]
    · have h1 : 2 ^ L + (2 ^ (r + 1) - 1) = 2 ^ 0 * (2 * (2 ^ (L - 1) + (2 ^ r - 1)) + 1) := by
        obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
        have h1' : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have h2' : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
        simp only [pow_zero, one_mul, Nat.succ_sub_one]
        zify [h1', h2']
        rw [pow_succ', pow_succ']; ring
      rw [h1, F_pow_two_mul_odd]
      have hsum : ∑ j ∈ Finset.range (m + 1), F (2 ^ (L - 1) + (2 ^ r - 1)) (j + 0) =
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (j + r + 2) (r + 2) + (L - 1 - r) * Nat.choose (j + r + 1) (r + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_zero]
        exact ih (by omega) (by omega) j
      rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hA : ∑ j ∈ Finset.range (m + 1), Nat.choose (j + r + 2) (r + 2) =
          Nat.choose (m + (r + 1) + 2) (r + 1 + 2) := by
        have := sum_choose_hockey (r + 2) m
        simpa [add_assoc] using this
      have hB : ∑ j ∈ Finset.range (m + 1), Nat.choose (j + r + 1) (r + 1) =
          Nat.choose (m + (r + 1) + 1) (r + 1 + 1) := by
        have := sum_choose_hockey (r + 1) m
        simpa [add_assoc] using this
      rw [hA, hB]
      have : L - 1 - r = L - (r + 1) := by omega
      rw [this]

lemma F_rec_not_all_ones : ∀ {A L : ℕ}, 0 < A → A < 2 ^ L →
    A < 2 ^ (Nat.log 2 A + 1) - 1 → ∀ m : ℕ,
    F (2 ^ L + A) m = (L - Nat.log 2 A) * F A m + F (b2 A) m := by
  intro A
  induction A using Nat.strong_induction_on with
  | h A ih =>
    intro L hApos hAlt hA_not_all m
    set r := padicValNat 2 A
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : 2 ^ r ∣ A)
    have hu_odd : u % 2 = 1 := by
      by_contra h
      have h2u : 2 ∣ u := by omega
      obtain ⟨v, rfl⟩ := h2u
      have hdv : 2 ^ (r + 1) ∣ A := ⟨v, by rw [hu, pow_succ']; ring⟩
      have := (padicValNat_dvd_iff_le (by omega : A ≠ 0)).mp hdv
      omega
    set s := u / 2
    have hA_eq : A = 2 ^ r * (2 * s + 1) := by rw [hu]; congr 1; omega
    by_cases hs0 : s = 0
    · -- Subcase 3i: A = 2^r with r >= 1
      have hA_pow : A = 2 ^ r := by simp [hA_eq, hs0]
      have hr1 : 1 ≤ r := by
        by_contra h
        have hr0 : r = 0 := by omega
        rw [hA_pow, hr0] at hA_not_all; norm_num at hA_not_all
      have hlogA : Nat.log 2 A = r := by rw [hA_pow, Nat.log_pow (by omega)]
      have hrL : r < L := by
        rw [hA_pow] at hAlt
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hAlt
      have hn_eq : 2 ^ L + A = 2 ^ r * (2 * 2 ^ (L - r - 1) + 1) := by
        rw [hA_pow]
        have : 2 ^ L = 2 ^ r * (2 * 2 ^ (L - r - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [this]; ring
      have hb2A : b2 A = 2 ^ (r - 1) * (2 * 1 + 1) := by
        rw [hA_pow, b2_pow_two hr1]
        have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
        rw [hpow]; ring
      rw [hn_eq, F_pow_two_mul_odd, hb2A, F_pow_two_mul_odd, hlogA]
      have hFA : F A m = ∑ j ∈ Finset.range (m + 1), F 0 (j + r) := by
        have : A = 2 ^ r * (2 * 0 + 1) := by simp [hA_pow]
        rw [this, F_pow_two_mul_odd]
      rw [hFA, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := F_pow_two (L - r - 1) (j + r)
      have h2 := F_pow_two_sub_one 1 (j + (r - 1))
      have h2' : 2 * F 1 (j + (r - 1)) = (j + r + 1) * (j + r) := by
        have hch : Nat.choose (j + (r - 1) + 1 + 1) (1 + 1) =
            (j + r + 1) * (j + r) / 2 := by
          have : j + (r - 1) + 1 + 1 = j + r + 1 := by omega
          rw [this, Nat.choose_two_right]; simp
        have hdiv : 2 ∣ (j + r + 1) * (j + r) := by
          rcases Nat.even_or_odd (j + r) with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact ⟨(2 * q + 1) * q, by rw [hq]; ring⟩
          · exact ⟨(q + 1) * (2 * q + 1), by rw [hq]; ring⟩
        have hF1 : F 1 (j + (r - 1)) = Nat.choose (j + (r - 1) + 1 + 1) (1 + 1) := by
          simpa using h2
        rw [hF1, hch, Nat.mul_div_cancel' hdiv]
      have h3 : F 0 (j + r) = j + r + 1 := F_zero_left (j + r)
      have h_eq : 2 * F (2 ^ (L - r - 1)) (j + r) =
          2 * ((L - r) * F 0 (j + r) + F 1 (j + (r - 1))) := by
        rw [h1, mul_add 2, h2', h3]
        have : 2 * (L - r - 1) + 2 = 2 * (L - r) := by omega
        zify [hr1, (by omega : r ≤ L), (by omega : 1 ≤ L - r)] at *
        nlinarith
      omega
    · -- Subcase 3ii: s > 0
      have hs_pos : 0 < s := by omega
      have hlogA : Nat.log 2 A = r + 1 + Nat.log 2 s := by
        rw [hA_eq]; exact log_two_mul_odd r s hs_pos
      have hlogA_lt : Nat.log 2 A < L := Nat.log_lt_of_lt_pow (by omega) hAlt
      have hr1L : r + 1 ≤ L := by omega
      have hn_eq : 2 ^ L + A = 2 ^ r * (2 * (2 ^ (L - r - 1) + s) + 1) := by
        rw [hA_eq]
        have : 2 ^ L = 2 ^ r * (2 * 2 ^ (L - r - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [this]; ring
      have hs_lt_pow : s < 2 ^ (L - r - 1) := by
        have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) s
        have h2 : 2 ^ (Nat.log 2 s + 1) ≤ 2 ^ (L - r - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      by_cases hs_all : s = 2 ^ (Nat.log 2 s + 1) - 1
      · -- Subcase 3ii-a: s = 2^t - 1 (all ones), so r >= 1
        set t := Nat.log 2 s + 1
        have ht1 : 1 ≤ t := by omega
        have htL : t ≤ L - r - 1 := by omega
        have hr1 : 1 ≤ r := by
          by_contra h
          have hr0 : r = 0 := by omega
          have hA_val : A = 2 ^ (t + 1) - 1 := by
            rw [hA_eq, hr0, pow_zero, one_mul, hs_all]
            change 2 * (2 ^ t - 1) + 1 = 2 ^ (t + 1) - 1
            have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
            have hpt : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
            omega
          have hlog_eq : Nat.log 2 A = t := by omega
          rw [hlog_eq, hA_val] at hA_not_all
          omega
        have hA_form : A = 2 ^ r * (2 ^ (t + 1) - 1) := by
          rw [hA_eq, hs_all]
          congr 1
          change 2 * (2 ^ t - 1) + 1 = 2 ^ (t + 1) - 1
          have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          have hpt : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
          omega
        have hb2A : b2 A = 2 ^ (r - 1) * (2 * (2 ^ (t + 1) - 1) + 1) := by
          rw [hA_form, b2_pow_two_mul_all_ones hr1 ht1]
          congr 1
          have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
          have hpt : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := pow_succ' 2 (t + 1)
          omega
        rw [hn_eq, F_pow_two_mul_odd, hb2A, F_pow_two_mul_odd]
        have hFA : F A m = ∑ j ∈ Finset.range (m + 1), F s (j + r) := by
          rw [hA_eq, F_pow_two_mul_odd]
        rw [hFA, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs_all, F_pow_two_add_all_ones ht1 htL (j + r),
          F_pow_two_sub_one t (j + r), F_pow_two_sub_one (t + 1) (j + (r - 1))]
        have heq1 : j + (r - 1) + (t + 1) + 1 = j + r + t + 1 := by omega
        rw [heq1]
        have hpas : Nat.choose (j + r + t + 2) (t + 2) =
            Nat.choose (j + r + t + 1) (t + 1) + Nat.choose (j + r + t + 1) (t + 2) := by
          have : j + r + t + 2 = (j + r + t + 1) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        rw [hpas]
        have hdiff : L - Nat.log 2 A = (L - r - 1 - t) + 1 := by omega
        rw [hdiff]
        ring
      · -- Subcase 3ii-b: s < 2^(log 2 s + 1) - 1
        have hs_not_all : s < 2 ^ (Nat.log 2 s + 1) - 1 := by
          have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) s; omega
        have hb2A : b2 A = 2 ^ r * (2 * b2 s + 1) := by
          rw [hA_eq]; exact b2_pow_two_mul_odd_of_lt hs_pos hs_not_all
        rw [hn_eq, F_pow_two_mul_odd, hb2A, F_pow_two_mul_odd]
        have hFA : F A m = ∑ j ∈ Finset.range (m + 1), F s (j + r) := by
          rw [hA_eq, F_pow_two_mul_odd]
        rw [hFA, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hs_lt_A : s < A := by
          rw [hA_eq]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; nlinarith
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih s hs_lt_A hs_pos hs_lt_pow hs_not_all (j + r)]
        have hdiff : L - r - 1 - Nat.log 2 s = L - Nat.log 2 A := by omega
        rw [hdiff]

lemma Q_eq_factorial_mul_F (k m : ℕ) :
    Q k (m : ℤ) = ((wt k + 1).factorial : ℤ) * (F k m : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0; rw [Q_zero, wt_zero, F_zero_left]; simp
    · set L := Nat.log 2 k
      set A := k - 2 ^ L
      have hge : 2 ^ L ≤ k := Nat.pow_log_le_self 2 hk0
      have hposL : 0 < 2 ^ L := by positivity
      have hAlt : A < 2 ^ L := by
        have hlt : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) k
        rw [pow_succ'] at hlt
        omega
      have hk_eq : k = 2 ^ L + A := by omega
      by_cases hA0 : A = 0
      · rw [hk_eq, hA0, add_zero, Q_pow_two]
        have hwt : wt (2 ^ L) = 1 := by rw [← mul_one (2 ^ L), wt_pow_two_mul]; decide
        rw [hwt]
        have hF := F_pow_two L m
        have hF' : (2 : ℤ) * (F (2 ^ L) m : ℤ) = ((m : ℤ) + 1) * ((m : ℤ) + 2 * (L : ℤ) + 2) := by
          exact_mod_cast hF
        simpa [Nat.factorial] using hF'.symm
      · have hApos : 0 < A := by omega
        by_cases hAall : A = 2 ^ (Nat.log 2 A + 1) - 1
        · set r := Nat.log 2 A + 1
          have hr1 : 1 ≤ r := by omega
          have hrL : r ≤ L := Nat.log_lt_of_lt_pow hA0 hAlt
          rw [hk_eq, hAall, Q_rec_all_ones hr1 hrL (m : ℤ), ← hAall, ih A (by omega)]
          have hwt_A : wt A = r := by rw [hAall, wt_pow_two_sub_one]
          have hwt_k : wt (2 ^ L + A) = r + 1 := by rw [wt_add_pow_two hAlt, hwt_A]
          rw [hwt_k, hwt_A]
          rw [hAall, F_pow_two_add_all_ones hr1 hrL m, F_pow_two_sub_one r m]
          have hfact : (r + 1 + 1).factorial = (r + 2) * (r + 1).factorial :=
            Nat.factorial_succ (r + 1)
          have hchoose : (r + 2) * Nat.choose (m + r + 2) (r + 2) =
              (m + r + 2) * Nat.choose (m + r + 1) (r + 1) := by
            have := mul_choose_succ (m + r + 1) (r + 1)
            have h1 : m + r + 1 + 1 = m + r + 2 := by omega
            have h2 : r + 1 + 1 = r + 2 := by omega
            rw [h1, h2] at this
            linarith
          have hchooseZ : ((r : ℤ) + 2) * (Nat.choose (m + r + 2) (r + 2) : ℤ) =
              ((m : ℤ) + (r : ℤ) + 2) * (Nat.choose (m + r + 1) (r + 1) : ℤ) := by
            exact_mod_cast hchoose
          have hfactZ : ((r + 1 + 1).factorial : ℤ) = ((r : ℤ) + 2) * ((r + 1).factorial : ℤ) := by
            exact_mod_cast hfact
          rw [hfactZ]
          have hLr : ((L - r : ℕ) : ℤ) = (L : ℤ) - (r : ℤ) := by omega
          push_cast
          rw [hLr]
          linear_combination -((r + 1).factorial : ℤ) * hchooseZ
        · have hA_not_all : A < 2 ^ (Nat.log 2 A + 1) - 1 := by
            have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) A; omega
          have hb2lt : b2 A < k := b2_lt_of_sub (by omega)
          rw [hk_eq, Q_rec_not_all_ones hApos hAlt hA_not_all (m : ℤ),
            ih A (by omega), ih (b2 A) hb2lt, F_rec_not_all_ones hApos hAlt hA_not_all m]
          have hwt_k : wt (2 ^ L + A) = wt A + 1 := wt_add_pow_two hAlt
          have hwt_b2 : wt (b2 A) = wt A + 1 := wt_b2_of_lt hApos hA_not_all
          rw [hwt_k, hwt_b2]
          have hfact : ((wt A + 1 + 1).factorial : ℤ) =
              ((wt A : ℤ) + 2) * ((wt A + 1).factorial : ℤ) := by
            exact_mod_cast Nat.factorial_succ (wt A + 1)
          have hlogA_le : Nat.log 2 A ≤ L := le_of_lt (Nat.log_lt_of_lt_pow hA0 hAlt)
          have hdiff : ((L - Nat.log 2 A : ℕ) : ℤ) = (L : ℤ) - (Nat.log 2 A : ℤ) := by omega
          rw [hfact]
          push_cast
          rw [hdiff]
          ring

lemma conjunct4 (m k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (wt k + 2), m ^ (i - 1) * T k i =
      (wt k + 1).factorial * A347205 (2 ^ m * (2 * k + 1)) := by
  have h := Q_eq_factorial_mul_F k m
  unfold Q F at h
  exact_mod_cast h

lemma conjunct1 (n : ℕ) : T n 1 = (wt n + 1).factorial * A347205 n := by
  have h := conjunct4 0 n
  have hIcc : Finset.Icc 1 (wt n + 2) = insert 1 (Finset.Icc 2 (wt n + 2)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)] at h
  have hrest : ∑ i ∈ Finset.Icc 2 (wt n + 2), 0 ^ (i - 1) * T n i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have : i - 1 ≠ 0 := by omega
    simp [zero_pow this]
  rw [hrest, add_zero] at h
  simpa [A347205_two_mul_add_one] using h

/-! ### Part 6: Weight-graded sum of `F` and Conjunct 3 -/

/-- `G N w m = ∑_{k < 2^N, wt k = w} F k m`. -/
def G (N w m : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range (2 ^ N)).filter (fun k => wt k = w), F k m

lemma sum_choose_range_diff (a b k : ℕ) :
    ∑ j ∈ Finset.range (b + 1), Nat.choose (a + j) k =
      Nat.choose (a + b + 1) (k + 1) - Nat.choose a (k + 1) := by
  induction b with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, add_zero]
    rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    omega
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : Nat.choose a (k + 1) ≤ Nat.choose (a + b + 1) (k + 1) :=
      Nat.choose_le_choose (k + 1) (by omega)
    have h1 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    have h2 : a + (b + 1) = a + b + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (a + b + 1) k]
    simp only [Nat.succ_eq_add_one]
    omega

lemma G_zero_w (N m : ℕ) : G N 0 m = m + 1 := by
  unfold G
  have hfilt : (Finset.range (2 ^ N)).filter (fun k => wt k = 0) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, wt_eq_zero_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨by positivity, rfl⟩
  rw [hfilt, Finset.sum_singleton, F_zero_left]

lemma G_rec (N w m : ℕ) :
    G N (w + 1) m = ∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), G (N - 1 - r) w (j + r) := by
  unfold G
  have hbij : ∑ k ∈ (Finset.range (2 ^ N)).filter (fun k => wt k = w + 1), F k m =
      ∑ r ∈ Finset.range N,
        ∑ s ∈ (Finset.range (2 ^ (N - 1 - r))).filter (fun s => wt s = w),
          F (2 ^ r * (2 * s + 1)) m := by
    rw [Finset.sum_sigma' (Finset.range N)
      (fun r => (Finset.range (2 ^ (N - 1 - r))).filter (fun s => wt s = w))
      (fun r s => F (2 ^ r * (2 * s + 1)) m)]
    refine Finset.sum_bij (fun k _ =>
      ⟨padicValNat 2 k, (k / 2 ^ padicValNat 2 k) / 2⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hk_ne : k ≠ 0 := by intro h0; subst h0; simp [wt_zero] at hk
      set r := padicValNat 2 k
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : 2 ^ r ∣ k)
      have hu_odd : u % 2 = 1 := by
        by_contra h
        have h2u : 2 ∣ u := by omega
        obtain ⟨v, rfl⟩ := h2u
        have hdv : 2 ^ (r + 1) ∣ k := ⟨v, by rw [hu, pow_succ']; ring⟩
        have := (padicValNat_dvd_iff_le hk_ne).mp hdv
        omega
      have hu_eq : k / 2 ^ r = u := by rw [hu, Nat.mul_div_right _ (by positivity)]
      have hrN : r < N := by
        have h1 : 2 ^ r ≤ k := by rw [hu]; exact Nat.le_mul_of_pos_right _ (by omega)
        have h2 : 2 ^ r < 2 ^ N := lt_of_le_of_lt h1 hk.1
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
      have hs_lt : u / 2 < 2 ^ (N - 1 - r) := by
        have hpow : 2 ^ N = 2 ^ r * (2 * 2 ^ (N - 1 - r)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hklt := hk.1
        rw [hu, hpow] at hklt
        have hult : u < 2 * 2 ^ (N - 1 - r) := lt_of_mul_lt_mul_left hklt (by positivity)
        omega
      have hwt_s : wt (u / 2) = w := by
        have hku : k = 2 ^ r * (2 * (u / 2) + 1) := by rw [hu]; congr 1; omega
        have hwt := hk.2
        rw [hku, wt_pow_two_mul, wt_two_mul_add_one] at hwt
        omega
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, hu_eq]
      exact ⟨hrN, hs_lt, hwt_s⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have hk₁_ne : k₁ ≠ 0 := by intro h0; subst h0; simp [wt_zero] at hk₁
      have hk₂_ne : k₂ ≠ 0 := by intro h0; subst h0; simp [wt_zero] at hk₂
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      set r₁ := padicValNat 2 k₁
      set r₂ := padicValNat 2 k₂
      have hr_eq : r₁ = r₂ := congrArg Sigma.fst heq
      have hs_eq : (k₁ / 2 ^ r₁) / 2 = (k₂ / 2 ^ r₂) / 2 :=
        eq_of_heq (Sigma.mk.inj heq).2
      obtain ⟨u₁, hu₁⟩ := (pow_padicValNat_dvd : 2 ^ r₁ ∣ k₁)
      obtain ⟨u₂, hu₂⟩ := (pow_padicValNat_dvd : 2 ^ r₂ ∣ k₂)
      have hu₁_odd : u₁ % 2 = 1 := by
        by_contra h
        obtain ⟨v, rfl⟩ := (by omega : 2 ∣ u₁)
        have hdv : 2 ^ (r₁ + 1) ∣ k₁ := ⟨v, by rw [hu₁, pow_succ']; ring⟩
        have := (padicValNat_dvd_iff_le hk₁_ne).mp hdv
        omega
      have hu₂_odd : u₂ % 2 = 1 := by
        by_contra h
        obtain ⟨v, rfl⟩ := (by omega : 2 ∣ u₂)
        have hdv : 2 ^ (r₂ + 1) ∣ k₂ := ⟨v, by rw [hu₂, pow_succ']; ring⟩
        have := (padicValNat_dvd_iff_le hk₂_ne).mp hdv
        omega
      have hdiv₁ : k₁ / 2 ^ r₁ = u₁ := by rw [hu₁, Nat.mul_div_right _ (by positivity)]
      have hdiv₂ : k₂ / 2 ^ r₂ = u₂ := by rw [hu₂, Nat.mul_div_right _ (by positivity)]
      rw [hdiv₁, hdiv₂] at hs_eq
      rw [hu₁, hu₂]
      change 2 ^ r₁ * u₁ = 2 ^ r₂ * u₂
      rw [hr_eq]; congr 1; omega
    · intro ⟨r, s⟩ hrs
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hrs
      rcases hrs with ⟨hrN, hs_lt, hwt_s⟩
      refine ⟨2 ^ r * (2 * s + 1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, by rw [wt_pow_two_mul, wt_two_mul_add_one, hwt_s]⟩
        have hpow : 2 ^ N = 2 ^ r * (2 * 2 ^ (N - 1 - r)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [hpow]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hv : padicValNat 2 (2 ^ r * (2 * s + 1)) = r := by
          rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * s + 1), add_zero]
        refine Sigma.ext hv ?_
        apply heq_of_eq
        dsimp only
        rw [hv, Nat.mul_div_right _ (by positivity)]
        omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hk_ne : k ≠ 0 := by intro h0; subst h0; simp [wt_zero] at hk
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      set r := padicValNat 2 k
      obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : 2 ^ r ∣ k)
      have hu_odd : u % 2 = 1 := by
        by_contra h
        obtain ⟨v, rfl⟩ := (by omega : 2 ∣ u)
        have hdv : 2 ^ (r + 1) ∣ k := ⟨v, by rw [hu, pow_succ']; ring⟩
        have := (padicValNat_dvd_iff_le hk_ne).mp hdv
        omega
      have hdiv : k / 2 ^ r = u := by rw [hu, Nat.mul_div_right _ (by positivity)]
      dsimp only
      congr 1
      change k = 2 ^ r * (2 * (k / 2 ^ r / 2) + 1)
      rw [hdiv, hu]; congr 1; omega
  rw [hbij]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [F_pow_two_mul_odd]
  rw [Finset.sum_comm]

lemma G_closed_form (w N m : ℕ) :
    (w + 1) * G N w m = (m + 1) * Nat.choose N w * Nat.choose (N + m + 1) w := by
  induction w generalizing N m with
  | zero =>
    simp [G_zero_w]
  | succ w ih =>
    rw [G_rec]
    suffices hZ : (((w + 1 + 1 : ℕ) : ℤ) * (w + 1 : ℤ)) *
        (∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), (G (N - 1 - r) w (j + r) : ℤ)) =
        ((w + 1 : ℤ) * ((m : ℤ) + 1) * (Nat.choose N (w + 1) : ℤ) *
          (Nat.choose (N + m + 1) (w + 1) : ℤ)) by
      have hwpos : (0 : ℤ) < (w + 1 : ℤ) := by positivity
      have hcast : ((w + 1 + 1 : ℕ) : ℤ) *
          (∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), (G (N - 1 - r) w (j + r) : ℤ)) =
          ((m : ℤ) + 1) * (Nat.choose N (w + 1) : ℤ) * (Nat.choose (N + m + 1) (w + 1) : ℤ) := by
        nlinarith
      exact_mod_cast hcast
    have hinner : ∀ r ∈ Finset.range N, ∀ j ∈ Finset.range (m + 1),
        (w + 1 : ℤ) * (G (N - 1 - r) w (j + r) : ℤ) =
          (((N + j + 1 : ℕ) : ℤ) - ((N - r : ℕ) : ℤ)) *
            (Nat.choose (N - 1 - r) w : ℤ) * (Nat.choose (N + j) w : ℤ) := by
      intro r hr j _
      have hrN : r < N := Finset.mem_range.mp hr
      have h1 := ih (N - 1 - r) (j + r)
      have h1Z : ((w + 1 : ℕ) : ℤ) * (G (N - 1 - r) w (j + r) : ℤ) =
          (((j + r + 1 : ℕ) : ℤ) * (Nat.choose (N - 1 - r) w : ℤ) *
            (Nat.choose (N - 1 - r + (j + r) + 1) w : ℤ)) := by
        exact_mod_cast h1
      have hidx : N - 1 - r + (j + r) + 1 = N + j := by omega
      rw [hidx] at h1Z
      have hcoeff : ((j + r + 1 : ℕ) : ℤ) = ((N + j + 1 : ℕ) : ℤ) - ((N - r : ℕ) : ℤ) := by
        omega
      rw [hcoeff] at h1Z
      simpa using h1Z
    have hsum1 : (w + 1 : ℤ) *
        (∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), (G (N - 1 - r) w (j + r) : ℤ)) =
        (∑ r ∈ Finset.range N, (Nat.choose (N - 1 - r) w : ℤ)) *
          (∑ j ∈ Finset.range (m + 1), ((N + j + 1 : ℕ) : ℤ) * (Nat.choose (N + j) w : ℤ)) -
        (∑ r ∈ Finset.range N, ((N - r : ℕ) : ℤ) * (Nat.choose (N - 1 - r) w : ℤ)) *
          (∑ j ∈ Finset.range (m + 1), (Nat.choose (N + j) w : ℤ)) := by
      rw [Finset.mul_sum]
      have hrew : ∑ r ∈ Finset.range N, (w + 1 : ℤ) *
          ∑ j ∈ Finset.range (m + 1), (G (N - 1 - r) w (j + r) : ℤ) =
          ∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1),
            ((Nat.choose (N - 1 - r) w : ℤ) *
              (((N + j + 1 : ℕ) : ℤ) * (Nat.choose (N + j) w : ℤ)) -
             (((N - r : ℕ) : ℤ) * (Nat.choose (N - 1 - r) w : ℤ)) *
              (Nat.choose (N + j) w : ℤ)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hinner r hr j hj]; ring
      rw [hrew]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hA : ∑ r ∈ Finset.range N, Nat.choose (N - 1 - r) w = Nat.choose N (w + 1) := by
      rcases N with _ | N'
      · simp
      · have hrev : ∑ r ∈ Finset.range (N' + 1), Nat.choose (N' + 1 - 1 - r) w =
            ∑ i ∈ Finset.range (N' + 1), Nat.choose (0 + i) w := by
          refine Finset.sum_bij (fun r _ => N' - r) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_range] at hr₁ hr₂; omega
          · intro i hi; simp only [Finset.mem_range] at hi
            exact ⟨N' - i, Finset.mem_range.mpr (by omega), by omega⟩
          · intro r hr; simp only [Finset.mem_range] at hr; congr 1; omega
        rw [hrev, sum_choose_range_diff 0 N' w]
        simp
    have hB : ∑ r ∈ Finset.range N, (N - r) * Nat.choose (N - 1 - r) w =
        (w + 1) * Nat.choose (N + 1) (w + 2) := by
      have hterm : ∀ r ∈ Finset.range N,
          (N - r) * Nat.choose (N - 1 - r) w = (w + 1) * Nat.choose (N - r) (w + 1) := by
        intro r hr
        have hrN : r < N := Finset.mem_range.mp hr
        have h1 := mul_choose_succ (N - 1 - r) w
        have h2 : N - 1 - r + 1 = N - r := by omega
        rw [h2] at h1
        exact h1
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rcases N with _ | N'
      · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < w + 2)]
      · have hrev : ∑ r ∈ Finset.range (N' + 1), Nat.choose (N' + 1 - r) (w + 1) =
            ∑ i ∈ Finset.range (N' + 1), Nat.choose (1 + i) (w + 1) := by
          refine Finset.sum_bij (fun r _ => N' - r) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_range] at hr₁ hr₂; omega
          · intro i hi; simp only [Finset.mem_range] at hi
            exact ⟨N' - i, Finset.mem_range.mpr (by omega), by omega⟩
          · intro r hr; simp only [Finset.mem_range] at hr; congr 1; omega
        rw [hrev, sum_choose_range_diff 1 N' (w + 1)]
        have h0 : Nat.choose 1 (w + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, Nat.sub_zero]
        congr 1; omega
    have hC : ∑ j ∈ Finset.range (m + 1), (N + j + 1) * Nat.choose (N + j) w =
        (w + 1) * (Nat.choose (N + m + 2) (w + 2) - Nat.choose (N + 1) (w + 2)) := by
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (N + j + 1) * Nat.choose (N + j) w = (w + 1) * Nat.choose (N + j + 1) (w + 1) :=
        fun j _ => mul_choose_succ (N + j) w
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have hshift : ∑ j ∈ Finset.range (m + 1), Nat.choose (N + j + 1) (w + 1) =
          ∑ j ∈ Finset.range (m + 1), Nat.choose (N + 1 + j) (w + 1) := by
        refine Finset.sum_congr rfl fun j _ => by congr 1; omega
      rw [hshift, sum_choose_range_diff (N + 1) m (w + 1)]
      congr 1; congr 1; omega
    have hD : ∑ j ∈ Finset.range (m + 1), Nat.choose (N + j) w =
        Nat.choose (N + m + 1) (w + 1) - Nat.choose N (w + 1) :=
      sum_choose_range_diff N m w
    have hAZ : (∑ r ∈ Finset.range N, (Nat.choose (N - 1 - r) w : ℤ)) =
        (Nat.choose N (w + 1) : ℤ) := by exact_mod_cast hA
    have hBZ : (∑ r ∈ Finset.range N, ((N - r : ℕ) : ℤ) * (Nat.choose (N - 1 - r) w : ℤ)) =
        (w + 1 : ℤ) * (Nat.choose (N + 1) (w + 2) : ℤ) := by exact_mod_cast hB
    have hCZ : (∑ j ∈ Finset.range (m + 1), ((N + j + 1 : ℕ) : ℤ) * (Nat.choose (N + j) w : ℤ)) =
        (w + 1 : ℤ) * ((Nat.choose (N + m + 2) (w + 2) : ℤ) -
          (Nat.choose (N + 1) (w + 2) : ℤ)) := by
      have hle : Nat.choose (N + 1) (w + 2) ≤ Nat.choose (N + m + 2) (w + 2) :=
        Nat.choose_le_choose (w + 2) (by omega)
      have hC' : (∑ j ∈ Finset.range (m + 1), ((N + j + 1 : ℕ) : ℤ) * (Nat.choose (N + j) w : ℤ)) =
          (((w + 1) * (Nat.choose (N + m + 2) (w + 2) - Nat.choose (N + 1) (w + 2)) : ℕ) : ℤ) := by
        exact_mod_cast hC
      rw [hC', Nat.cast_mul, Nat.cast_sub hle]; push_cast; rfl
    have hDZ : (∑ j ∈ Finset.range (m + 1), (Nat.choose (N + j) w : ℤ)) =
        (Nat.choose (N + m + 1) (w + 1) : ℤ) - (Nat.choose N (w + 1) : ℤ) := by
      have hle : Nat.choose N (w + 1) ≤ Nat.choose (N + m + 1) (w + 1) :=
        Nat.choose_le_choose (w + 1) (by omega)
      have hD' : (∑ j ∈ Finset.range (m + 1), (Nat.choose (N + j) w : ℤ)) =
          ((Nat.choose (N + m + 1) (w + 1) - Nat.choose N (w + 1) : ℕ) : ℤ) := by
        exact_mod_cast hD
      rw [hD', Nat.cast_sub hle]
    have hstep : (((w + 1 + 1 : ℕ) : ℤ) * (w + 1 : ℤ)) *
        (∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), (G (N - 1 - r) w (j + r) : ℤ)) =
        ((w + 1 + 1 : ℕ) : ℤ) * ((w + 1 : ℤ) *
          (∑ r ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), (G (N - 1 - r) w (j + r) : ℤ))) := by
      ring
    rw [hstep, hsum1, hAZ, hBZ, hCZ, hDZ]
    have hch1 : ((w + 1 + 1 : ℕ) : ℤ) * (Nat.choose (N + m + 2) (w + 2) : ℤ) =
        ((N + m + 2 : ℕ) : ℤ) * (Nat.choose (N + m + 1) (w + 1) : ℤ) := by
      have := mul_choose_succ (N + m + 1) (w + 1)
      have h1 : N + m + 1 + 1 = N + m + 2 := by omega
      have h2 : w + 1 + 1 = w + 2 := by omega
      rw [h1, h2] at this
      exact_mod_cast this.symm
    have hch2 : ((w + 1 + 1 : ℕ) : ℤ) * (Nat.choose (N + 1) (w + 2) : ℤ) =
        ((N + 1 : ℕ) : ℤ) * (Nat.choose N (w + 1) : ℤ) := by
      have := mul_choose_succ N (w + 1)
      have h2 : w + 1 + 1 = w + 2 := by omega
      rw [h2] at this
      exact_mod_cast this.symm
    push_cast at hch1 hch2 ⊢
    linear_combination (w + 1 : ℤ) * (Nat.choose N (w + 1) : ℤ) * hch1 -
      (w + 1 : ℤ) * (Nat.choose (N + m + 1) (w + 1) : ℤ) * hch2

/-- Rational helper `u n = ∑_{k=0}^n C(n, k) / (k + 2)!`. -/
def uRat (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ) / ((k + 2).factorial : ℚ)

lemma uRat_diff (n : ℕ) :
    uRat (n + 1) - uRat n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℚ) / ((k + 3).factorial : ℚ) := by
  unfold uRat
  rw [Finset.sum_range_succ' (fun k => (Nat.choose (n + 1) k : ℚ) / ((k + 2).factorial : ℚ)) (n + 1),
      Finset.sum_range_succ' (fun k => (Nat.choose n k : ℚ) / ((k + 2).factorial : ℚ)) n]
  simp only [Nat.choose_zero_right, Nat.cast_one]
  have h0 : (Nat.choose n (n + 1) : ℚ) / ((n + 1 + 2).factorial : ℚ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hpad : ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℚ) / ((k + 1 + 2).factorial : ℚ) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : ℚ) / ((k + 1 + 2).factorial : ℚ) := by
    rw [Finset.sum_range_succ, h0, add_zero]
  rw [hpad]
  have hsub : (∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ℚ) / ((k + 1 + 2).factorial : ℚ)) +
        1 / ((0 + 2).factorial : ℚ) -
      ((∑ k ∈ Finset.range (n + 1), (Nat.choose n (k + 1) : ℚ) / ((k + 1 + 2).factorial : ℚ)) +
        1 / ((0 + 2).factorial : ℚ)) =
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose (n + 1) (k + 1) : ℚ) / ((k + 1 + 2).factorial : ℚ) -
         (Nat.choose n (k + 1) : ℚ) / ((k + 1 + 2).factorial : ℚ)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_succ_succ, Nat.cast_add]
  have : k + 1 + 2 = k + 3 := by omega
  rw [this]; ring

lemma uRat_rec (n : ℕ) :
    ((n : ℚ) + 4) * (uRat (n + 2) - uRat (n + 1)) - uRat (n + 1) =
      ((n : ℚ) + 1) * (uRat (n + 1) - uRat n) := by
  rw [uRat_diff (n + 1), uRat_diff n, Finset.mul_sum, Finset.mul_sum]
  unfold uRat
  rw [← Finset.sum_sub_distrib]
  have htop : ((n : ℚ) + 4) * ((Nat.choose (n + 1) (n + 1) : ℚ) / ((n + 1 + 3).factorial : ℚ)) -
      (Nat.choose (n + 1) (n + 1) : ℚ) / ((n + 1 + 2).factorial : ℚ) = 0 := by
    have hfact : ((n + 1 + 3).factorial : ℚ) = ((n : ℚ) + 4) * ((n + 1 + 2).factorial : ℚ) := by
      have : (n + 1 + 3).factorial = (n + 4) * (n + 1 + 2).factorial := by
        have : n + 1 + 3 = (n + 1 + 2) + 1 := by omega
        rw [this, Nat.factorial_succ]
      exact_mod_cast this
    have hne : ((n + 1 + 2).factorial : ℚ) ≠ 0 := by positivity
    have hne4 : ((n : ℚ) + 4) ≠ 0 := by positivity
    rw [hfact]; field_simp [hne, hne4]; ring
  rw [Finset.sum_range_succ _ (n + 1), htop, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfact : ((k + 3).factorial : ℚ) = ((k : ℚ) + 3) * ((k + 2).factorial : ℚ) := by
    have : (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
    exact_mod_cast this
  have hch : ((n : ℚ) + 1 - (k : ℚ)) * (Nat.choose (n + 1) k : ℚ) =
      ((n : ℚ) + 1) * (Nat.choose n k : ℚ) := by
    have hnat : (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
      have h2 := mul_choose_succ n (n - k)
      have h3 : n + 1 - k = (n - k) + 1 := by omega
      rw [← Nat.choose_symm (by omega : k ≤ n + 1), ← Nat.choose_symm hk_le, h3]
      exact h2.symm
    have hcast : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
      rw [Nat.cast_sub (by omega : k ≤ n + 1)]; push_cast; rfl
    have hnatQ : ((n + 1 - k : ℕ) : ℚ) * (Nat.choose (n + 1) k : ℚ) =
        ((n + 1 : ℕ) : ℚ) * (Nat.choose n k : ℚ) := by exact_mod_cast hnat
    rw [hcast] at hnatQ; push_cast at hnatQ; exact hnatQ
  have hne : ((k + 2).factorial : ℚ) ≠ 0 := by positivity
  have hne3 : ((k : ℚ) + 3) ≠ 0 := by positivity
  rw [hfact]
  field_simp [hne, hne3]
  linear_combination hch

lemma A052852_eq_uRat (n : ℕ) :
    (A052852 (n + 1) : ℚ) = ((n + 2).factorial : ℚ) * uRat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [A052852, uRat]
    | 1 =>
      simp [A052852, uRat, Finset.sum_range_succ]
      norm_num
    | n' + 2 =>
      have hrec : A052852 (n' + 3) =
          (2 * ((n' + 1 : ℕ) : ℤ) + 4) * A052852 (n' + 2) -
          (((n' + 1 : ℕ) : ℤ) ^ 2 + 2 * ((n' + 1 : ℕ) : ℤ)) * A052852 (n' + 1) := by
        simp [A052852]
      have hrecQ : (A052852 (n' + 3) : ℚ) =
          (2 * (n' : ℚ) + 6) * (A052852 (n' + 2) : ℚ) -
          ((n' : ℚ) + 1) * ((n' : ℚ) + 3) * (A052852 (n' + 1) : ℚ) := by
        have : (A052852 (n' + 3) : ℚ) =
            (2 * ((n' + 1 : ℕ) : ℚ) + 4) * (A052852 (n' + 2) : ℚ) -
            (((n' + 1 : ℕ) : ℚ) ^ 2 + 2 * ((n' + 1 : ℕ) : ℚ)) * (A052852 (n' + 1) : ℚ) := by
          exact_mod_cast hrec
        push_cast at this; linarith
      rw [hrecQ, ih (n' + 1) (by omega), ih n' (by omega)]
      have hf1 : ((n' + 4).factorial : ℚ) = ((n' : ℚ) + 4) * ((n' + 3).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ (n' + 3)
      have hf2 : ((n' + 3).factorial : ℚ) = ((n' : ℚ) + 3) * ((n' + 2).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ (n' + 2)
      have hu := uRat_rec n'
      rw [show n' + 2 + 2 = n' + 4 by omega, show n' + 1 + 2 = n' + 3 by omega, hf1]
      linear_combination -((n' + 3).factorial : ℚ) * hu + ((n' : ℚ) + 1) * uRat n' * hf2

lemma sum_choose_factorial_eq_A052852 (n : ℕ) :
    (∑ w ∈ Finset.range (n + 1),
      (w.factorial : ℤ) * (Nat.choose n w : ℤ) * (Nat.choose (n + 2) w : ℤ)) =
      A052852 (n + 1) := by
  suffices hQ : (∑ w ∈ Finset.range (n + 1),
      (w.factorial : ℚ) * (Nat.choose n w : ℚ) * (Nat.choose (n + 2) w : ℚ)) =
      (A052852 (n + 1) : ℚ) by
    exact_mod_cast hQ
  rw [A052852_eq_uRat, uRat, Finset.mul_sum]
  refine Finset.sum_bij (fun w _ => n - w) ?_ ?_ ?_ ?_
  · intro w hw; simp only [Finset.mem_range] at hw ⊢; omega
  · intro w₁ hw₁ w₂ hw₂ h; simp only [Finset.mem_range] at hw₁ hw₂; omega
  · intro k hk; simp only [Finset.mem_range] at hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro w hw
    have hwle : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    have hsym : (Nat.choose n w : ℚ) = (Nat.choose n (n - w) : ℚ) := by
      exact_mod_cast (Nat.choose_symm hwle).symm
    have hch : (w.factorial : ℚ) * (Nat.choose (n + 2) w : ℚ) =
        ((n + 2).factorial : ℚ) / (((n - w + 2).factorial : ℚ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : w ≤ n + 2)
      have hsub : n + 2 - w = n - w + 2 := by omega
      rw [hsub] at hnat
      have hQ : (Nat.choose (n + 2) w : ℚ) * (w.factorial : ℚ) * ((n - w + 2).factorial : ℚ) =
          ((n + 2).factorial : ℚ) := by exact_mod_cast hnat
      have hne : ((n - w + 2).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hne]; linarith
    rw [hsym]
    calc (w.factorial : ℚ) * (Nat.choose n (n - w) : ℚ) * (Nat.choose (n + 2) w : ℚ)
        = (Nat.choose n (n - w) : ℚ) * ((w.factorial : ℚ) * (Nat.choose (n + 2) w : ℚ)) := by ring
      _ = (Nat.choose n (n - w) : ℚ) * (((n + 2).factorial : ℚ) / ((n - w + 2).factorial : ℚ)) := by
            rw [hch]
      _ = ((n + 2).factorial : ℚ) * ((Nat.choose n (n - w) : ℚ) / ((n - w + 2).factorial : ℚ)) := by
            ring

lemma wt_le_of_lt_pow_two {k n : ℕ} (hk : k < 2 ^ n) : wt k ≤ n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [wt_zero]
  | succ n ih =>
    rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hk2 : k = 2 * q := by omega
      rw [hk2, wt_two_mul]
      have : q < 2 ^ n := by rw [pow_succ'] at hk; omega
      exact le_trans (ih this) (Nat.le_succ n)
    · rw [hq, wt_two_mul_add_one]
      have : q < 2 ^ n := by rw [pow_succ'] at hk; omega
      exact Nat.succ_le_succ (ih this)

lemma conjunct3 (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Icc 1 (wt k + 2), (T k j : ℤ) =
      2 * A052852 (n + 1) := by
  have hinner : ∀ k ∈ Finset.range (2 ^ n),
      ∑ j ∈ Finset.Icc 1 (wt k + 2), (T k j : ℤ) = ((wt k + 1).factorial : ℤ) * (F k 1 : ℤ) := by
    intro k _
    have h := Q_eq_factorial_mul_F k 1
    unfold Q at h
    simpa using h
  rw [Finset.sum_congr rfl hinner]
  have hgroup : ∑ k ∈ Finset.range (2 ^ n), ((wt k + 1).factorial : ℤ) * (F k 1 : ℤ) =
      ∑ w ∈ Finset.range (n + 1),
        ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k => wt k = w),
          ((w + 1).factorial : ℤ) * (F k 1 : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt)
      (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le_of_lt_pow_two (Finset.mem_range.mp hk))))]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [hgroup]
  have hterm : ∀ w ∈ Finset.range (n + 1),
      ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k => wt k = w),
        ((w + 1).factorial : ℤ) * (F k 1 : ℤ) =
      2 * ((w.factorial : ℤ) * (Nat.choose n w : ℤ) * (Nat.choose (n + 2) w : ℤ)) := by
    intro w _
    rw [← Finset.mul_sum]
    have hG : (w + 1) * G n w 1 = 2 * Nat.choose n w * Nat.choose (n + 2) w := by
      simpa [add_assoc] using G_closed_form w n 1
    have hGZ : ((w + 1 : ℕ) : ℤ) * (G n w 1 : ℤ) =
        2 * (Nat.choose n w : ℤ) * (Nat.choose (n + 2) w : ℤ) := by exact_mod_cast hG
    have hfact : ((w + 1).factorial : ℤ) = ((w + 1 : ℕ) : ℤ) * (w.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_succ w
    have hsumG : ∑ k ∈ (Finset.range (2 ^ n)).filter (fun k => wt k = w), (F k 1 : ℤ) =
        (G n w 1 : ℤ) := by
      unfold G; push_cast; rfl
    rw [hsumG, hfact]
    linear_combination (w.factorial : ℤ) * hGZ
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_factorial_eq_A052852]

end OeisA358631Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a358631.main :=
  ⟨OeisA358631Proof.conjunct1, OeisA358631Proof.conjunct2,
   OeisA358631Proof.conjunct3, OeisA358631Proof.conjunct4⟩
