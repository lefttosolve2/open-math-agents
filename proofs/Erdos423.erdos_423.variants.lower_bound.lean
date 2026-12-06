import FormalConjectures.ErdosProblems.«423»

open Erdos423 Finset Filter Asymptotics

private def L4 (k : ℕ) : ℕ := 2 ^ (8 ^ (k + 1))

private lemma L5 (k : ℕ) : L4 (k + 1) = L4 k ^ 8 := by rw [L4, L4, pow_succ 8, pow_mul]

private lemma L6 (k : ℕ) : L4 k + 1 ≤ L4 (k + 1) := by
  have hp : 2 ≤ L4 k := Nat.le_self_pow (by positivity) _
  rw [L5]; exact (show L4 k + 1 ≤ L4 k ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) (by decide))

private lemma L7 : Monotone L4 := monotone_nat_of_le_succ fun k => (Nat.le_succ _).trans (L6 k)

private lemma L8 (k : ℕ) : 256 ≤ L4 k ∧ k + 1 ≤ L4 k :=
  ⟨(by decide : 256 ≤ L4 0).trans (L7 (Nat.zero_le _)),
    Nat.rec (by decide) (fun k ih => (Nat.add_le_add_right ih 1).trans (L6 k)) k⟩

private lemma L3 {a : ℕ → ℕ} (ha : IsHofstadterSeq a) (d c : ℕ) (hN : 256 ≤ 2 ^ d) (hc : c ≤ 2 ^ d)
    (h9 : ∀ n, 2 ^ d ≤ n → n ≤ (2 ^ d) ^ 8 → a n = n + c) : False := by
  set N : ℕ := 2 ^ d
  set S := ∑ l ∈ Ico 1 N, a l
  set z := N + c - 1
  set m := 6 + 2 * d
  set t := 2 ^ m
  set P := 2 ^ (2 * m + 1)
  have ht : t = 64 * N ^ 2 := by dsimp [t, m, N]; rw [pow_add, ← pow_mul, mul_comm 2 d]; norm_num
  have hP : P = 2 * t ^ 2 := by dsimp [P, t]; rw [pow_succ, two_mul, pow_add, pow_two, mul_comm]
  have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
  have hS : S ≤ 2 * N ^ 2 := by
    have haN := h9 N le_rfl (Nat.le_self_pow (by decide) _)
    calc S ≤ ∑ _ ∈ Ico 1 N, (N + c) := sum_le_sum fun l hl => by
            rw [mem_Ico] at hl; rw [← haN]; exact ((ha.lt_iff_lt hl.1 (by omega)).2 hl.2).le
      _ ≤ N * (N + c) := by rw [sum_const, smul_eq_mul, Nat.card_Ico]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ 2 * N ^ 2 := by nlinarith
  have hbound : P ≤ N ^ 8 := by
    have : 8192 ≤ N ^ 4 := (by decide : 8192 ≤ 256 ^ 4).trans (Nat.pow_le_pow_left hN 4)
    calc P = 8192 * N ^ 4 := by rw [hP, ht]; ring
      _ ≤ N ^ 4 * N ^ 4 := Nat.mul_le_mul_right _ this
      _ = N ^ 8 := by rw [← pow_add]
  have hPt : 4 * t ≤ P := by rw [hP, ht]; nlinarith
  have h1 := (ha.2.2 (P - c) (by omega)).1
  rw [h9 _ (by omega) (by omega), Nat.sub_add_cancel (by omega : c ≤ P)] at h1
  obtain ⟨i, j, hi, hij, hjbound, heq⟩ := h1
  rw [← Ico_succ_right_eq_Icc] at heq; change P = ∑ l ∈ Ico i (j + 1), a l at heq
  have hj : N ≤ j := by
    by_contra! h
    have : (∑ l ∈ Ico i (j + 1), a l) ≤ S := sum_le_sum_of_subset fun l hl => by simp at hl ⊢; omega
    omega
  have h3 (k : ℕ) (hk : N ≤ k) (hkj : k ≤ j + 1) :
      2 * (∑ l ∈ Ico k (j + 1), a l) + (k + c - 1) * (k + c) = (j + c) * (j + c + 1) := by
    rw [sum_congr rfl fun l hl => h9 l (hk.trans (mem_Ico.1 hl).1) (by have := (mem_Ico.1 hl).2; omega),
      sum_Ico_add' (fun n : ℕ => n)]
    have hsum := sum_range_add_sum_Ico (fun n : ℕ => n) (Nat.add_le_add_right hkj c)
    have hs1 := sum_range_id_mul_two (k + c)
    have hs2 := sum_range_id_mul_two (j + 1 + c)
    rw [show j + 1 + c - 1 = j + c by omega] at hs2
    nlinarith
  by_cases hNi : N ≤ i
  · have hf := h3 i hNi (by omega); rw [← heq] at hf
    have h4 : j + 1 - i + i = j + 1 := by omega
    have h5 : i + c - 1 + 1 = i + c := by omega
    have h6 : (j + 1 - i) * (i + j + 2 * c) = 2 ^ (2 * m + 2) := by
      rw [show 2 ^ (2 * m + 2) = 2 * P by simp [P, pow_succ, mul_comm]]
      nlinarith [congrArg (· * (i + j + 2 * c)) h4, congrArg (· * (i + c)) h5]
    have heven {x : ℕ} (hx : 1 < x) (hd : x ∣ 2 ^ (2 * m + 2)) : Even x := by
      obtain ⟨r, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      cases r with | zero => simp at hx | succ r => exact ⟨2 ^ r, by rw [pow_succ]; ring⟩
    obtain ⟨p, hp⟩ := heven (by omega) ⟨_, h6.symm⟩
    obtain ⟨q, hq⟩ := heven (by omega) ⟨_, h6.symm.trans (mul_comm _ _)⟩
    omega
  · set A := ∑ l ∈ Ico i N, a l
    have hA : A ≤ S := sum_le_sum_of_subset fun l hl => by simp at hl ⊢; omega
    have hsplit : A + ∑ l ∈ Ico N (j + 1), a l = P := by
      dsimp [A]; rw [sum_Ico_consecutive _ (by omega : i ≤ N) (by omega : N ≤ j + 1)]; exact heq.symm
    have hf := h3 N le_rfl (by omega)
    have hz : N + c = z + 1 := by omega
    have h8 : (4 * t) ^ 2 + (2 * z + 1) ^ 2 = (2 * (j + c) + 1) ^ 2 + 8 * A := by
      rw [show N + c - 1 = z from rfl, hz] at hf; nlinarith
    have h0 : (2 * z + 1) ^ 2 < 4 * t := by
      have : (2 * z + 1) ^ 2 ≤ (4 * N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hN1 : 1 ≤ N := by omega
      rw [ht]; nlinarith only [this, hN1]
    rcases lt_or_gt_of_ne (fun h : 4 * t = 2 * (j + c) + 1 => by have := congrArg (· % 2) h; simp [Nat.mul_mod] at this) with hlt | hgt
    · have : (4 * t + 1) ^ 2 ≤ (2 * (j + c) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith only [h8, this, h0]
    · have : (2 * (j + c) + 1) ^ 2 ≤ (4 * t - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hsub : 4 * t - 1 + 1 = 4 * t := by omega
      have h8A : 8 * A < 4 * t := by rw [ht]; omega
      nlinarith only [h8, this, congrArg (· * (4 * t - 1)) hsub, h0, h8A]

theorem OMA.solution : type_of% @Erdos423.erdos_423.variants.lower_bound := by
  intro a ha
  have hL9 : ∀ k, k ≤ a (L4 k) - L4 k := fun k => by
    induction k with
    | zero => omega
    | succ k ih =>
      have hN := (L8 k).1; have hk : k ≤ L4 k := (Nat.le_succ k).trans (L8 k).2
      by_contra! h
      exact L3 ha (8 ^ (k + 1)) k hN hk fun n hn hn' => by
        change L4 k ≤ n at hn; change n ≤ L4 k ^ 8 at hn'; rw [← L5] at hn'
        have := erdos_423.variants.nondecreasing a ha (L4 k) n (by omega) hn
        have := erdos_423.variants.nondecreasing a ha n (L4 (k + 1)) (by omega) hn'
        have := ha.le_apply n (by omega); omega
  let C : ℝ := 3 * Real.log 8 + |Real.log (Real.log 2)|
  have h11 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (L4 1)] with n hn
  have hex : ∃ t, n < L4 t := ⟨n, by have := (L8 n).2; omega⟩
  set m := Nat.find hex
  have hm : n < L4 m := Nat.find_spec hex
  have hm1 : 1 < m := by by_contra! h; have := L7 h; omega
  set k := m - 1
  have hkn : L4 k ≤ n := le_of_not_gt (Nat.find_min hex (by omega : k < m))
  have hnu : n < L4 (k + 1) := by rwa [show k + 1 = m by omega]
  have hN1 := (L8 1).1
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have h12 : 1 ≤ Real.log n := by simpa using Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hn3)
  have hu : Real.log (Real.log n) < (k + 2 : ℝ) * Real.log 8 + Real.log (Real.log 2) := by
    have hlt := Real.log_lt_log (by linarith) (Real.log_lt_log (by linarith) (by exact_mod_cast hnu : (n : ℝ) < L4 (k + 1)))
    have hlog : Real.log (Real.log (L4 (k + 1) : ℝ)) = (k + 2 : ℝ) * Real.log 8 + Real.log (Real.log 2) := by
      have h10 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      simp only [L4, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) h10.ne', Real.log_pow]
      push_cast; ring
    rwa [hlog] at hlt
  have h14 : (k : ℝ) ≤ (a n : ℝ) - n := by
    have := erdos_423.variants.nondecreasing a ha (L4 k) n (by have := (L8 k).1; omega) hkn
    have := hL9 k; have := ha.le_apply n (by omega)
    exact le_sub_iff_add_le.2 (by exact_mod_cast (show k + n ≤ a n by omega))
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  rw [Real.norm_of_nonneg (Real.log_nonneg h12), Real.norm_of_nonneg (by linarith)]
  calc _ ≤ C * k := by
        dsimp [C]
        nlinarith [le_abs_self (Real.log (Real.log 2)), mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) h11,
          mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) (abs_nonneg (Real.log (Real.log 2)))]
    _ ≤ _ := mul_le_mul_of_nonneg_left h14 hC
