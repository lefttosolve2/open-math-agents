import OMAStatements.S_mo_212062
import Mathlib

-- Credit: @Oceanswave

namespace OMA.P212062

private def seq (n : ℕ) : ℕ :=
  n + ∑ k ∈ Finset.range (n + 1), k.factorial * (n / 2 ^ k)

private lemma seq_eq_sum_of_le {n N : ℕ} (hN : n ≤ N) :
    seq n = n + ∑ k ∈ Finset.range (N + 1), k.factorial * (n / 2 ^ k) := by
  dsimp only [seq]
  congr 1
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  simp only [Finset.mem_range, not_lt] at hk
  have hlt : n < 2 ^ k := lt_of_le_of_lt (by omega : n ≤ k) k.lt_two_pow_self
  rw [Nat.div_eq_of_lt hlt, mul_zero]

private lemma seq_eq_sum_log {n : ℕ} (hn : 0 < n) :
    seq n = n + ∑ k ∈ Finset.range (Nat.log 2 n + 1), k.factorial * (n / 2 ^ k) := by
  set K : ℕ := Nat.log 2 n
  have hK_le : K ≤ n := le_trans K.lt_two_pow_self.le (Nat.pow_log_le_self 2 hn.ne')
  dsimp only [seq]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  simp only [Finset.mem_range, not_lt] at hk
  have hlt : n < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
      (Nat.pow_le_pow_right (by norm_num) hk)
  rw [Nat.div_eq_of_lt hlt, mul_zero]

private lemma seq_strictMono : StrictMono seq := by
  intro m n hmn
  rw [seq_eq_sum_of_le hmn.le]
  dsimp only [seq]
  have hsum : (∑ k ∈ Finset.range (n + 1), k.factorial * (m / 2 ^ k)) ≤
      ∑ k ∈ Finset.range (n + 1), k.factorial * (n / 2 ^ k) :=
    Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.div_le_div_right hmn.le)
  omega

private lemma pow_le_factorial_add (m j : ℕ) : m ^ j ≤ (m + j).factorial := by
  induction j with
  | zero => exact Nat.factorial_pos m
  | succ j ih =>
    rw [pow_succ, show m + (j + 1) = (m + j) + 1 by omega, Nat.factorial_succ, mul_comm (m + j + 1)]
    exact Nat.mul_le_mul ih (by omega)

private lemma pow_four_le_two_pow (k : ℕ) (hk : 16 ≤ k) : k ^ 4 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (by omega : 15 ≤ k) with rfl | hlt
    · norm_num
    · have ih' : k ^ 4 ≤ 2 ^ k := ih (by omega)
      have hk16 : 16 ≤ k := by omega
      have h1 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 4 := by
        have hk2 : k ^ 2 ≤ k ^ 3 := by
          rw [pow_succ]
          exact Nat.le_mul_of_pos_right _ (by omega)
        have hk1 : k ≤ k ^ 3 := by
          calc k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
            _ = k ^ 2 := by ring
            _ ≤ k ^ 3 := hk2
        have hk0 : 1 ≤ k ^ 3 := by omega
        have hk4 : 16 * k ^ 3 ≤ k ^ 4 := by
          calc 16 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk16
            _ = k ^ 4 := by ring
        omega
      calc (k + 1) ^ 4 = k ^ 4 + (4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1) := by ring
        _ ≤ k ^ 4 + k ^ 4 := Nat.add_le_add_left h1 _
        _ = 2 * k ^ 4 := by ring
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (k + 1) := by ring

private lemma seq_superpoly (d : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, n ^ d < seq n := by
  set B : ℕ := 2 ^ d
  have hB_pos : 1 ≤ B := Nat.one_le_pow d 2 (by norm_num)
  refine Filter.eventually_atTop.mpr ⟨2 ^ (8 * B ^ 2), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) _) hn
  set K : ℕ := Nat.log 2 n
  have hK_ge : 8 * B ^ 2 ≤ K := (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').mpr hn
  have h2K_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hK_mem : K ∈ Finset.range (n + 1) := by
    simp only [Finset.mem_range]
    exact lt_of_lt_of_le K.lt_two_pow_self (le_trans h2K_le (Nat.le_succ n))
  have hdiv_ge : 1 ≤ n / 2 ^ K :=
    (Nat.le_div_iff_mul_le (pow_pos (by norm_num) K)).mpr (by rw [one_mul]; exact h2K_le)
  have hfact_le : K.factorial ≤ seq n := by
    calc K.factorial = K.factorial * 1 := (mul_one _).symm
      _ ≤ K.factorial * (n / 2 ^ K) := Nat.mul_le_mul_left _ hdiv_ge
      _ ≤ ∑ k ∈ Finset.range (n + 1), k.factorial * (n / 2 ^ k) :=
        Finset.single_le_sum (f := fun k => k.factorial * (n / 2 ^ k))
          (fun _ _ => Nat.zero_le _) hK_mem
      _ ≤ seq n := Nat.le_add_left _ _
  set m : ℕ := K / 2
  have hm_ge : 4 * B ^ 2 ≤ m := by omega
  have h2m_le : 2 * m ≤ K := by omega
  have hK1_le : K + 1 ≤ 2 * m + 2 := by omega
  have hmm_le : m ^ m ≤ K.factorial := by
    calc m ^ m ≤ (m + m).factorial := pow_le_factorial_add m m
      _ = (2 * m).factorial := by rw [two_mul]
      _ ≤ K.factorial := Nat.factorial_le h2m_le
  have hnd_le : n ^ d ≤ B ^ 2 * (B ^ 2) ^ m := by
    have hn_le : n ≤ 2 ^ (2 * m + 2) :=
      le_trans hn_lt.le (Nat.pow_le_pow_right (by norm_num) hK1_le)
    calc n ^ d ≤ (2 ^ (2 * m + 2)) ^ d := Nat.pow_le_pow_left hn_le d
      _ = (2 ^ d) ^ (2 * m + 2) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = B ^ (2 * m + 2) := rfl
      _ = B ^ 2 * (B ^ 2) ^ m := by
        rw [pow_add, mul_comm (B ^ (2 * m)), pow_mul]
  have hB2_lt : B ^ 2 < 4 ^ m := by
    have hB2_pos : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hB_pos
    calc B ^ 2 < 4 * B ^ 2 := by omega
      _ ≤ m := hm_ge
      _ < 2 ^ m := m.lt_two_pow_self
      _ ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have hB2m_pos : 0 < (B ^ 2) ^ m := pow_pos (pow_pos (by omega) 2) m
  have hstrict : B ^ 2 * (B ^ 2) ^ m < m ^ m := by
    calc B ^ 2 * (B ^ 2) ^ m < 4 ^ m * (B ^ 2) ^ m := Nat.mul_lt_mul_of_pos_right hB2_lt hB2m_pos
      _ = (4 * B ^ 2) ^ m := (mul_pow 4 (B ^ 2) m).symm
      _ ≤ m ^ m := Nat.pow_le_pow_left hm_ge m
  exact lt_of_le_of_lt hnd_le (lt_of_lt_of_le hstrict (le_trans hmm_le hfact_le))

private lemma seq_subexp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (seq n : ℝ) < (1 + ε) ^ n := by
  obtain ⟨c₀, hc₀⟩ := exists_nat_gt (1 / ε)
  set c : ℕ := c₀ + 1
  have hc_pos : 0 < c := Nat.succ_pos c₀
  have h2_le_pow : (2 : ℝ) ≤ (1 + ε) ^ c := by
    have h1 : (1 : ℝ) < (c : ℝ) * ε := by
      have hlt : 1 / ε < (c : ℝ) := lt_trans hc₀ (by exact_mod_cast Nat.lt_succ_self c₀)
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    have hbern : (1 : ℝ) + (c : ℝ) * ε ≤ (1 + ε) ^ c := one_add_mul_le_pow (by linarith) c
    linarith
  set K₀ : ℕ := max 16 (8 * c + 16)
  refine Filter.eventually_atTop.mpr ⟨2 ^ K₀, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) _) hn
  set K : ℕ := Nat.log 2 n
  have hK_ge : K₀ ≤ K := (Nat.le_log_iff_pow_le (by norm_num) hn_pos.ne').mpr hn
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK_ge
  have hKc : 8 * c + 16 ≤ K := le_trans (le_max_right _ _) hK_ge
  have h2K_le : 2 ^ K ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hsum_le : (∑ k ∈ Finset.range (K + 1), k.factorial * (n / 2 ^ k)) ≤
      (K + 1) * (K.factorial * n) := by
    calc ∑ k ∈ Finset.range (K + 1), k.factorial * (n / 2 ^ k)
        ≤ ∑ _k ∈ Finset.range (K + 1), K.factorial * n :=
          Finset.sum_le_sum fun k hk =>
            Nat.mul_le_mul (Nat.factorial_le (by simp only [Finset.mem_range] at hk; omega))
              (Nat.div_le_self n (2 ^ k))
      _ = (K + 1) * (K.factorial * n) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hseq_lt : seq n < 2 ^ ((K + 1) * (K + 2)) := by
    have hKfact : K.factorial ≤ (K + 2) ^ K :=
      le_trans (Nat.factorial_le_pow K) (Nat.pow_le_pow_left (by omega) K)
    have h1_le : 1 ≤ (K + 2) ^ K := Nat.one_le_pow K (K + 2) (by omega)
    have hcoef : 1 + (K + 1) * K.factorial ≤ (K + 2) ^ (K + 1) := by
      calc 1 + (K + 1) * K.factorial
          ≤ (K + 2) ^ K + (K + 1) * (K + 2) ^ K :=
            Nat.add_le_add h1_le (Nat.mul_le_mul_left _ hKfact)
        _ = (K + 2) * (K + 2) ^ K := by ring
        _ = (K + 2) ^ (K + 1) := by rw [pow_succ, mul_comm]
    have hK2_le : K + 2 ≤ 2 ^ (K + 1) := (K + 1).lt_two_pow_self
    have hpow_le : (K + 2) ^ (K + 1) ≤ 2 ^ ((K + 1) * (K + 1)) := by
      calc (K + 2) ^ (K + 1) ≤ (2 ^ (K + 1)) ^ (K + 1) := Nat.pow_le_pow_left hK2_le _
        _ = 2 ^ ((K + 1) * (K + 1)) := (pow_mul 2 (K + 1) (K + 1)).symm
    have hseq_le : seq n ≤ (K + 2) ^ (K + 1) * n := by
      rw [seq_eq_sum_log hn_pos]
      calc n + ∑ k ∈ Finset.range (K + 1), k.factorial * (n / 2 ^ k)
          ≤ n + (K + 1) * (K.factorial * n) := Nat.add_le_add_left hsum_le n
        _ = (1 + (K + 1) * K.factorial) * n := by ring
        _ ≤ (K + 2) ^ (K + 1) * n := Nat.mul_le_mul_right n hcoef
    calc seq n ≤ (K + 2) ^ (K + 1) * n := hseq_le
      _ ≤ 2 ^ ((K + 1) * (K + 1)) * n := Nat.mul_le_mul_right n hpow_le
      _ < 2 ^ ((K + 1) * (K + 1)) * 2 ^ (K + 1) :=
        Nat.mul_lt_mul_of_pos_left hn_lt (pow_pos (by norm_num) _)
      _ = 2 ^ ((K + 1) * (K + 2)) := by
        rw [← pow_add, show (K + 1) * (K + 1) + (K + 1) = (K + 1) * (K + 2) by ring]
  have hexp_le : (K + 1) * (K + 2) ≤ n / c := by
    refine (Nat.le_div_iff_mul_le hc_pos).mpr ?_
    have hquad : (K + 1) * (K + 2) ≤ 4 * K ^ 2 := by
      calc (K + 1) * (K + 2) ≤ (2 * K) * (2 * K) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * K ^ 2 := by ring
    have hcub : c * ((K + 1) * (K + 2)) ≤ K ^ 4 := by
      have h1 : c * ((K + 1) * (K + 2)) ≤ 4 * c * K ^ 2 := by
        calc c * ((K + 1) * (K + 2)) ≤ c * (4 * K ^ 2) := Nat.mul_le_mul_left c hquad
          _ = 4 * c * K ^ 2 := by ring
      have h2 : 4 * c * K ^ 2 ≤ K ^ 3 := by
        calc 4 * c * K ^ 2 ≤ K * K ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = K ^ 3 := by ring
      have h3 : K ^ 3 ≤ K ^ 4 := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_right _ (by omega)
      exact le_trans (le_trans h1 h2) h3
    calc (K + 1) * (K + 2) * c = c * ((K + 1) * (K + 2)) := mul_comm _ _
      _ ≤ K ^ 4 := hcub
      _ ≤ 2 ^ K := pow_four_le_two_pow K hK16
      _ ≤ n := h2K_le
  have hcast : (seq n : ℝ) < (2 : ℝ) ^ ((K + 1) * (K + 2)) := by
    exact_mod_cast hseq_lt
  have hmul_le : c * (n / c) ≤ n := by
    rw [mul_comm]
    exact Nat.div_mul_le_self n c
  calc (seq n : ℝ) < (2 : ℝ) ^ ((K + 1) * (K + 2)) := hcast
    _ ≤ (2 : ℝ) ^ (n / c) := pow_le_pow_right₀ (by norm_num) hexp_le
    _ ≤ ((1 + ε) ^ c) ^ (n / c) := pow_le_pow_left₀ (by norm_num) h2_le_pow (n / c)
    _ = (1 + ε) ^ (c * (n / c)) := (pow_mul (1 + ε) c (n / c)).symm
    _ ≤ (1 + ε) ^ n := pow_le_pow_right₀ (by linarith) hmul_le

private lemma modEq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ) (p : ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD p]) : (∑ i ∈ s, f i) ≡ ∑ i ∈ s, g i [MOD p] := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Nat.ModEq.refl 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma seq_periodic (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, seq (n + t) ≡ seq n [MOD p] := by
  refine ⟨p * 2 ^ p, mul_pos hp.pos (pow_pos (by norm_num) p), fun n => ?_⟩
  set t : ℕ := p * 2 ^ p
  rw [seq_eq_sum_of_le (Nat.le_add_right n t)]
  dsimp only [seq]
  have hhead : n + t ≡ n [MOD p] := by
    have ht0 : t ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p _)
    simpa only [add_zero] using ht0.add_left n
  refine hhead.add (modEq_sum (Finset.range (n + t + 1)) _ _ p fun k _ => ?_)
  by_cases hpk : p ≤ k
  · have hdvd : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
    have h1 : k.factorial * ((n + t) / 2 ^ k) ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd _)
    have h2 : k.factorial * (n / 2 ^ k) ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd _)
    exact h1.trans h2.symm
  · have hkp : k ≤ p := by omega
    have h2p : 2 ^ p = 2 ^ (p - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkp]
    have ht_eq : t = (p * 2 ^ (p - k)) * 2 ^ k := by
      dsimp only [t]
      rw [h2p, mul_assoc]
    have hdiv : (n + t) / 2 ^ k = n / 2 ^ k + p * 2 ^ (p - k) := by
      rw [ht_eq, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) k)]
    rw [hdiv, mul_add]
    have hmul0 : k.factorial * (p * 2 ^ (p - k)) ≡ 0 [MOD p] := by
      refine Nat.modEq_zero_iff_dvd.mpr ?_
      exact ⟨k.factorial * 2 ^ (p - k), by ring⟩
    simpa only [add_zero] using hmul0.add_left (k.factorial * (n / 2 ^ k))

end OMA.P212062

open OMA.P212062 in
theorem OMA.solution : type_of% @OMA.S_mo_212062.main :=
  ⟨seq, seq_strictMono, seq_superpoly, seq_subexp, 0, fun p _ hp => seq_periodic p hp⟩
