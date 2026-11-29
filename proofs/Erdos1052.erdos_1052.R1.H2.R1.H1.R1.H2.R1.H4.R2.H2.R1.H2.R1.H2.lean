import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1.H2:
-- hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R1.H2.R1
-- Credit: @jack-uf
--
-- Proves padicValNat 2 n <= 19 for z in {139, 157} when a = padicValNat 2 n = 2 mod 4.
-- Method:
--   1. Split the leading z-leaf q0 (277 for z = 139, 313 for z = 157) out of the raw z-leaf
--      product so it uses its tightened Graham path weight beta(q0) instead of (q0+1)/(q0-1).
--   2. Bound the remaining z-leaves via zleaf_mass (J = 3, X = 10^6): <= 100066/100000 for 139
--      and <= 100050/100000 for 157.
--   3. Pull 8191 out of mersenne_bound (leaving tail <= 32768/32767 for Mersenne primes >= 2^17-1).
--   4. Refine case3_iv (7, 13, 103 in P) by splitting on 823 in P (and on 2503 for z = 157;
--      on 8191, 8863, 16381 for z = 139). Every branch closes strictly below 2.

namespace Erdos1052H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound zleaf_form filter_mem_singleton B_nonneg master_gen
  three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 hiding H1 H2 H3 main

private theorem mersenne_small5 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  by_cases h8 : q < 8191
  · rcases mersenne_small hq hk h8 with rfl | rfl | rfl | rfl <;> omega
  · have hk13 : 13 ≤ k := by
      by_contra h
      have : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hk17 : k < 17 := by
      by_contra h
      have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases k
    · omega
    · have hq14 : q = 16383 := by omega
      subst hq14; norm_num at hq
    · have hq15 : q = 32767 := by omega
      subst hq15; norm_num at hq
    · have hq16 : q = 65535 := by omega
      subst hq16; norm_num at hq

private theorem mersenne_bound5 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤ β 3 * β 7 * β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({3, 7, 31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small5 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2.1
      · exact h1.2.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d, e⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity

private theorem child_cases_z {N c z : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N ∨ 2 * c * z ≤ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo
      rw [h] at h'
      exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    by_cases hqz : (k / 2 ^ k.factorization 2).minFac = z
    · right
      have hzo : z ≤ k / 2 ^ k.factorization 2 := hqz ▸ Nat.minFac_le hopos
      calc 2 * c * z = c * (2 * z) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hzo)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o
    · left
      have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
        hmin _ hq hq2 hqz ((hqo.trans hok).mul_left c)
      have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
      calc 2 * c * c = c * (2 * c) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o

private theorem R103_no823 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 103 ≤ c') (hne : p ≠ 823) : 13183 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 103 * 2 ^ 7 ≤ 103 * 2 ^ i := Nat.mul_le_mul_left 103 h1
      omega
    have hp_eq : p = 103 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne; first | (norm_num at hne; done) | (norm_num at hp))
  · clear h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R823_139 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 823 ≤ c') : 228793 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 823 * 2 ^ 9 ≤ 823 * 2 ^ i := Nat.mul_le_mul_left 823 h1
      omega
    have hp_eq : p = 823 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R823_157 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → 823 ≤ c') : 258421 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 823 * 2 ^ 9 ≤ 823 * 2 ^ i := Nat.mul_le_mul_left 823 h1
      omega
    have hp_eq : p = 823 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

private theorem R277_simple {p : ℕ} (hp : p.Prime) (hd : 277 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 277 ≤ c') : 8863 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 277 * 2 ^ 5 ≤ 277 * 2 ^ i := Nat.mul_le_mul_left 277 h1
      omega
    have hp_eq : p = 277 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

private theorem R277_no8863 {p : ℕ} (hp : p.Prime) (hd : 277 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 277 ≤ c') (hne : p ≠ 8863) : 77005 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 277 * 2 ^ 9 ≤ 277 * 2 ^ i := Nat.mul_le_mul_left 277 h1
      omega
    have hp_eq : p = 277 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne; first | (norm_num at hne; done) | (norm_num at hp))
  · clear h2 hp2; omega
  · clear h2 hp2; omega

set_option maxHeartbeats 1600000 in
private theorem R8863_139 {p : ℕ} (hp : p.Prime) (hd : 8863 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 8863 ≤ c') : 2463913 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 8863 * 2 ^ 9 ≤ 8863 * 2 ^ i := Nat.mul_le_mul_left 8863 h1
      omega
    have hp_eq : p = 8863 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

set_option maxHeartbeats 1600000 in
private theorem R8191_no16381 {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 8191 ≤ c') (hne : p ≠ 16381) : 262111 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt hne
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 8191 * 2 ^ 5 ≤ 8191 * 2 ^ i := Nat.mul_le_mul_left 8191 h1
      omega
    have hp_eq : p = 8191 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne; first | (norm_num at hne; done) | (norm_num at hp))
  · clear h2 hp2; omega
  · clear h2 hp2; omega

set_option maxHeartbeats 1600000 in
private theorem R16381_139 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 139 → c' ∣ p + 1 → 16381 ≤ c') : 4553917 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 9 := by
      by_contra hcon
      have h1 : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 16381 * 2 ^ 9 ≤ 16381 * 2 ^ i := Nat.mul_le_mul_left 16381 h1
      omega
    have hp_eq : p = 16381 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

private theorem R313_simple {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → 313 ≤ c') : 2503 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 313 * 2 ^ 3 ≤ 313 * 2 ^ i := Nat.mul_le_mul_left 313 h1
      omega
    have hp_eq : p = 313 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

private theorem R313_no2503 {p : ℕ} (hp : p.Prime) (hd : 313 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → 313 ≤ c') (hne : p ≠ 2503) : 40063 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 7 := by
      by_contra hcon
      have h1 : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 313 * 2 ^ 7 ≤ 313 * 2 ^ i := Nat.mul_le_mul_left 313 h1
      omega
    have hp_eq : p = 313 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp hne; first | (norm_num at hne; done) | (norm_num at hp))
  · clear h2 hp2; omega
  · clear h2 hp2; omega

private theorem R2503_157 {p : ℕ} (hp : p.Prime) (hd : 2503 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 157 → c' ∣ p + 1 → 2503 ≤ c') : 20023 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (by omega) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 3 := by
      by_contra hcon
      have h1 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 2503 * 2 ^ 3 ≤ 2503 * 2 ^ i := Nat.mul_le_mul_left 2503 h1
      omega
    have hp_eq : p = 2503 * 2 ^ i - 1 := by rw [← hi, Nat.add_sub_cancel]
    clear hlt hi h2 hp2
    interval_cases i
    all_goals (rw [hp_eq] at hp; norm_num at hp)
  · clear h2 hp2; omega
  · clear h2 hp2; omega

private theorem master_leaf_q0 {m K K' q0 : ℕ} {N P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → q0 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191 ∧ 1 ≤ β q0)
    (hfin : 1048577 / 1048576 * (R * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  set Z := (P.filter (fun q => g q ∉ P)).filter
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℚ, Λ = ∏ q ∈ Z.erase q0, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := ⟨_, rfl⟩
  have hΛ0 : (0 : ℚ) ≤ Λ := by
    rw [hΛdef]
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).le.trans
        (hB q (hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).2
  have hβq0 : (0 : ℚ) ≤ β q0 := by linarith [h1.2.2.2.2.2]
  have hzleaves : ∏ q ∈ Z, β q ≤ β q0 * Λ := by
    by_cases hq0 : q0 ∈ Z
    · rw [← Finset.mul_prod_erase Z β hq0, hΛdef]
      refine mul_le_mul_of_nonneg_left ?_ hβq0
      exact Finset.prod_le_prod
        (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).le)
        (fun q hq => (hB q (hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)).2)
    · have hΛeq : Λ = ∏ q ∈ Z, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
        rw [hΛdef, Finset.erase_eq_of_notMem hq0]
      have hle : ∏ q ∈ Z, β q ≤ Λ := by
        rw [hΛeq]
        exact Finset.prod_le_prod
          (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
          (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)
      calc ∏ q ∈ Z, β q ≤ 1 * Λ := by linarith
        _ ≤ β q0 * Λ := mul_le_mul_of_nonneg_right h1.2.2.2.2.2 hΛ0
  have hΛK : (K' : ℚ) / K * Λ ≤ R := by
    rw [hΛdef]
    refine hKK.2 (Z.erase q0)
      (fun q hq => hLP q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)
      (fun h => (Finset.mem_erase.mp h).1 rfl)
      (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)
    refine ⟨hleaf q hqL, ?_⟩
    rintro ⟨k, hk⟩
    apply hne
    have h2 : (2 ^ k).factorization 2 = k := by
      rw [Nat.Prime.factorization_pow Nat.prime_two]
      simp
    rw [hk, h2, Nat.div_self (Nat.two_pow_pos k)]
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
    refine mersenne_bound5 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩)
      ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) := by
    obtain ⟨a, b, c, d, e, _⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (β q0 * Λ) * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ (mul_nonneg hβq0 hΛ0)
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * ((K' : ℚ) / K) :=
    mul_le_mul_of_nonneg_right hT hKr0
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
  have hD : (K' : ℚ) / K * Λ * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767))) ≤
      R * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767))) :=
    mul_le_mul_of_nonneg_right hΛK (mul_nonneg hβq0 hM0)
  have hfinal : (2 : ℚ) ≤
      1048577 / 1048576 * (R * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)))) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ 1048577 / 1048576 * ((K' : ℚ) / K) *
          ((β q0 * Λ) * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767))) := hC
      _ = 1048577 / 1048576 * ((K' : ℚ) / K * Λ *
          (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)))) := by ring
      _ ≤ 1048577 / 1048576 * (R * (β q0 * ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)))) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
  linarith

private theorem not_mem_31 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) : 31 ∉ P := by
  intro h31
  have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h13
    · exact h31
  have h := S_abund hP (K_pos hN hK) hKK E hsub
  revert h
  decide

private theorem not_mem_127 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) : 127 ∉ P := by
  intro h127
  have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h13
    · exact h103
    · exact h127
  have h := S_abund hP (K_pos hN hK) hKK E hsub
  revert h
  decide

-- Shared cases ii (13 not in P), iii (103 not in P), ivb (823 not in P) for any q0 with simple child bound t0.
private theorem case3_ii_q0 {m K K' q0 t0 : ℕ} {N P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → q0 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h13 : 13 ∉ P)
    (hq0_ne : q0 ≠ 3 ∧ q0 ≠ 5 ∧ q0 ≠ 7 ∧ q0 ≠ 31 ∧ q0 ≠ 127 ∧ q0 ≠ 8191)
    (hq0_lo : 2 ≤ q0) (ht0_lo : 2 * q0 ≤ t0 + 1)
    (hRq0 : ∀ p ∈ P, q0 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → q0 ≤ c') → t0 ≤ p)
    (hfin : 1048577 / 1048576 * (R * (((((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1))) *
      (((8 / 5 : ℚ) * (8 / 7 * (224 / 222)) * (16 / 15) * (128 / 127 * (32258 / 32256)) * (8192 / 8190)) *
        (32768 / 32767)))) < 2) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨S1, -, -, -, -, S4b, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (224 / 222) else if p = 127 then 128 / 127 * (32258 / 32256) else
      if p = q0 then (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg hq0_ne.2.2.2.1.symm]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8190 := by rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg hq0_ne.2.2.2.2.2.symm]; norm_num
  have bq0 : β q0 = (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) := by
    rw [hβ, if_neg hq0_ne.1, if_neg hq0_ne.2.1, if_neg hq0_ne.2.2.1, if_neg hq0_ne.2.2.2.2.1, if_pos rfl]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → c ≠ q0 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e127 eq0 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127, if_neg eq0]
  have hq0B : 1 + 1 / (q0 : ℚ) ≤ β q0 ∧ β q0 ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
    rw [bq0]
    have hq0q : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0_lo
    have ht0q : (3 : ℚ) ≤ t0 := by exact_mod_cast (by omega : 3 ≤ t0)
    have he1 : 1 + 1 / (q0 : ℚ) = ((q0 : ℚ) + 1) / q0 := by field_simp
    have ht1 : (1 : ℚ) ≤ ((t0 : ℚ) + 1) / ((t0 : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    constructor
    · rw [he1]; exact le_mul_of_one_le_right (div_nonneg (by linarith) (by linarith)) ht1
    · rw [← he1]; exact B_step hq0_lo ht0_lo
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases eq0 : p = q0
    · subst p; exact hq0B
    rw [bd p e3 e5 e7 e127 eq0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      have hge : 223 ≤ p := R7 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h13 (S1 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h13 (h ▸ hp))
      rw [b7]
      exact step_ge (t := 223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases eq0 : c = q0
    · subst c
      have hge : t0 ≤ p := hRq0 p hp hd hmin
      rw [bq0]
      refine step_ge (t := t0) (by omega) hge (hB p hp).2 ?_
      have hq0q : (0 : ℚ) < q0 := by exact_mod_cast (by omega : 0 < q0)
      have he1 : 1 + 1 / (q0 : ℚ) = ((q0 : ℚ) + 1) / q0 := by field_simp
      rw [he1]
    exact absurd (bd c e3 e5 e7 e127 eq0) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num,
      by rw [b127]; norm_num, by rw [b8191]; norm_num, ?_⟩
    have : (0 : ℚ) ≤ 1 / (q0 : ℚ) := by positivity
    linarith [hq0B.1]
  · rw [b3, b7, b31, b127, b8191, bq0]; exact hfin

private theorem case3_iii_q0 {m K K' q0 t0 : ℕ} {N P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → q0 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∉ P)
    (hq0_ne : q0 ≠ 3 ∧ q0 ≠ 5 ∧ q0 ≠ 7 ∧ q0 ≠ 13 ∧ q0 ≠ 31 ∧ q0 ≠ 127 ∧ q0 ≠ 8191)
    (hq0_lo : 2 ≤ q0) (ht0_lo : 2 * q0 ≤ t0 + 1)
    (hRq0 : ∀ p ∈ P, q0 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → q0 ≤ c') → t0 ≤ p)
    (hfin : 1048577 / 1048576 * (R * (((((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1))) *
      (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (32258 / 32256)) * (8192 / 8190)) *
        (32768 / 32767)))) < 2) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
  have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
  have h17 : 17 ∉ P := fun h => by have := T3 17 h (by norm_num); omega
  have h43 : 43 ∉ P := fun h => h11 (S1 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) 43 h (by norm_num))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (1664 / 1662)) else
      if p = 13 then 14 / 13 * (1664 / 1662) else if p = 31 then 1 else
      if p = 127 then 128 / 127 * (32258 / 32256) else
      if p = q0 then (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8190 := by
    rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg hq0_ne.2.2.2.2.2.2.symm]; norm_num
  have bq0 : β q0 = (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) := by
    rw [hβ, if_neg hq0_ne.1, if_neg hq0_ne.2.1, if_neg hq0_ne.2.2.1, if_neg hq0_ne.2.2.2.1,
      if_neg hq0_ne.2.2.2.2.1, if_neg hq0_ne.2.2.2.2.2.1, if_pos rfl]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → c ≠ q0 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e31 e127 eq0 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127, if_neg eq0]
  have hq0B : 1 + 1 / (q0 : ℚ) ≤ β q0 ∧ β q0 ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
    rw [bq0]
    have hq0q : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0_lo
    have ht0q : (3 : ℚ) ≤ t0 := by exact_mod_cast (by omega : 3 ≤ t0)
    have he1 : 1 + 1 / (q0 : ℚ) = ((q0 : ℚ) + 1) / q0 := by field_simp
    have ht1 : (1 : ℚ) ≤ ((t0 : ℚ) + 1) / ((t0 : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    constructor
    · rw [he1]; exact le_mul_of_one_le_right (div_nonneg (by linarith) (by linarith)) ht1
    · rw [← he1]; exact B_step hq0_lo ht0_lo
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases eq0 : p = q0
    · subst p; exact hq0B
    rw [bd p e3 e5 e7 e13 e31 e127 eq0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      have hge : 1663 ≤ p := R13 (hP p hp).1 hd
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => by have := hmin 11 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
        (fun h => h17 (S1 17 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (fun h => h43 (S1 43 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp h))
        (S4b 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp)
        (fun h => h103 (h ▸ hp))
      rw [b13]
      exact step_ge (t := 1663) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127
      have hge : 32257 ≤ p := R127 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
      rw [b127]
      exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases eq0 : c = q0
    · subst c
      have hge : t0 ≤ p := hRq0 p hp hd hmin
      rw [bq0]
      refine step_ge (t := t0) (by omega) hge (hB p hp).2 ?_
      have hq0q : (0 : ℚ) < q0 := by exact_mod_cast (by omega : 0 < q0)
      have he1 : 1 + 1 / (q0 : ℚ) = ((q0 : ℚ) + 1) / q0 := by field_simp
      rw [he1]
    exact absurd (bd c e3 e5 e7 e13 e31 e127 eq0) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31],
      by rw [b127]; norm_num, by rw [b8191]; norm_num, ?_⟩
    have : (0 : ℚ) ≤ 1 / (q0 : ℚ) := by positivity
    linarith [hq0B.1]
  · rw [b3, b7, b31, b127, b8191, bq0]; exact hfin

private theorem case3_ivb_q0 {m K K' q0 t0 : ℕ} {N P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → q0 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∉ P)
    (hq0_ne : q0 ≠ 3 ∧ q0 ≠ 5 ∧ q0 ≠ 7 ∧ q0 ≠ 13 ∧ q0 ≠ 31 ∧ q0 ≠ 103 ∧ q0 ≠ 127 ∧ q0 ≠ 8191)
    (hq0_lo : 2 ≤ q0) (ht0_lo : 2 * q0 ≤ t0 + 1)
    (hRq0 : ∀ p ∈ P, q0 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → q0 ≤ c') → t0 ≤ p)
    (hfin : 1048577 / 1048576 * (R * (((((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1))) *
      (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182)))) * 1 * 1 * (8192 / 8190)) *
        (32768 / 32767)))) < 2) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
  have h127 : 127 ∉ P := not_mem_127 hP hN hK hKK.1 E h3 h5 h7 h13 h103
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) else
      if p = 13 then 14 / 13 * (104 / 103 * (13184 / 13182)) else
      if p = 103 then 104 / 103 * (13184 / 13182) else if p = 31 then 1 else if p = 127 then 1 else
      if p = q0 then (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (13184 / 13182))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (13184 / 13182)) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (13184 / 13182) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8190 := by
    rw [hβ, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg hq0_ne.2.2.2.2.2.2.2.symm]; norm_num
  have bq0 : β q0 = (((q0 : ℚ) + 1) / q0) * (((t0 : ℚ) + 1) / ((t0 : ℚ) - 1)) := by
    rw [hβ, if_neg hq0_ne.1, if_neg hq0_ne.2.1, if_neg hq0_ne.2.2.1, if_neg hq0_ne.2.2.2.1,
      if_neg hq0_ne.2.2.2.2.2.1, if_neg hq0_ne.2.2.2.2.1, if_neg hq0_ne.2.2.2.2.2.2.1, if_pos rfl]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 → c ≠ q0 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e31 e127 eq0 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127, if_neg eq0]
  have hq0B : 1 + 1 / (q0 : ℚ) ≤ β q0 ∧ β q0 ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
    rw [bq0]
    have hq0q : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0_lo
    have ht0q : (3 : ℚ) ≤ t0 := by exact_mod_cast (by omega : 3 ≤ t0)
    have he1 : 1 + 1 / (q0 : ℚ) = ((q0 : ℚ) + 1) / q0 := by field_simp
    have ht1 : (1 : ℚ) ≤ ((t0 : ℚ) + 1) / ((t0 : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    constructor
    · rw [he1]; exact le_mul_of_one_le_right (div_nonneg (by linarith) (by linarith)) ht1
    · rw [← he1]; exact B_step hq0_lo ht0_lo
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases eq0 : p = q0
    · subst p; exact hq0B
    rw [bd p e3 e5 e7 e13 e103 e31 e127 eq0]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      have hge : 13183 ≤ p := R103_no823 (hP p hp).1 hd
        (fun c' h1 h2 h3 => if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega
          else hmin c' h1 h2 hcN h3)
        (fun h => h823 (h ▸ hp))
      rw [b103]
      exact step_ge (t := 13183) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    by_cases eq0 : c = q0
    · subst c
      have hge : t0 ≤ p := hRq0 p hp hd hmin
      rw [bq0]
      refine step_ge (t := t0) (by omega) hge (hB p hp).2 ?_
      have hq0q : (0 : ℚ) < q0 := by exact_mod_cast (by omega : 0 < q0)
      have he1 : 1 + 1 / (q0 : ℚ) = ((q0 : ℚ) + 1) / q0 := by field_simp
      rw [he1]
    exact absurd (bd c e3 e5 e7 e13 e103 e31 e127 eq0) hne
  · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31],
      by rw [b127], by rw [b8191]; norm_num, ?_⟩
    have : (0 : ℚ) ≤ 1 / (q0 : ℚ) := by positivity
    linarith [hq0B.1]
  · rw [b3, b7, b31, b127, b8191, bq0]; exact hfin

-- Remaining case3_iva subcases for z = 139 (7, 13, 103, 823 in P).
private theorem case3_iva_139_no8191 {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ ({139} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧ ({139} : Finset ℕ).card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({139} : Finset ℕ))
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → 277 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({139} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100066 / 100000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∈ P)
    (h8191 : 8191 ∉ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
  have h127 : 127 ∉ P := not_mem_127 hP hN hK hKK.1 E h3 h5 h7 h13 h103
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792)))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))) else
      if p = 103 then 104 / 103 * (824 / 823 * (228794 / 228792)) else
      if p = 823 then 824 / 823 * (228794 / 228792) else
      if p = 31 then 1 else if p = 127 then 1 else if p = 8191 then 1 else
      if p = 277 then 278 / 277 * (8864 / 8862) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792)))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 823 * (228794 / 228792)) := by rw [hβ]; norm_num
  have b823 : β 823 = 824 / 823 * (228794 / 228792) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 1 := by rw [hβ]; norm_num
  have b277 : β 277 = 278 / 277 * (8864 / 8862) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 →
      c ≠ 8191 → c ≠ 277 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e823 e31 e127 e8191 e277 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823,
        if_neg e31, if_neg e127, if_neg e8191, if_neg e277]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e823 : p = 823
    · subst e823; rw [b823]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; exact absurd hp h8191
    by_cases e277 : p = 277
    · subst e277; rw [b277]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e8191 e277]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      obtain rfl : p = 823 := S2 103 (by norm_num) (by norm_num) (by decide) p hp 823 h823 hd (by norm_num)
      rw [b103, b823]; norm_num
    by_cases e823 : c = 823
    · subst e823
      have hge : 228793 ≤ p := R823_139 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b823]; exact step_ge (t := 228793) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191; exact absurd hc h8191
    by_cases e277 : c = 277
    · subst e277
      have hge : 8863 ≤ p := R277_simple (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b277]; exact step_ge (t := 8863) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e8191 e277) hne
  · rw [b3, b7, b31, b127, b8191, b277]; norm_num
  · rw [b3, b7, b31, b127, b8191, b277]; norm_num

private theorem case3_iva_139_no8863 {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ ({139} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧ ({139} : Finset ℕ).card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({139} : Finset ℕ))
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → 277 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({139} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100066 / 100000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∈ P)
    (h8863 : 8863 ∉ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
  have h127 : 127 ∉ P := not_mem_127 hP hN hK hKK.1 E h3 h5 h7 h13 h103
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792)))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))) else
      if p = 103 then 104 / 103 * (824 / 823 * (228794 / 228792)) else
      if p = 823 then 824 / 823 * (228794 / 228792) else
      if p = 31 then 1 else if p = 127 then 1 else
      if p = 277 then 278 / 277 * (77006 / 77004) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792)))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 823 * (228794 / 228792)) := by rw [hβ]; norm_num
  have b823 : β 823 = 824 / 823 * (228794 / 228792) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8190 := by rw [hβ]; norm_num
  have b277 : β 277 = 278 / 277 * (77006 / 77004) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 →
      c ≠ 277 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e823 e31 e127 e277 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823,
        if_neg e31, if_neg e127, if_neg e277]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e823 : p = 823
    · subst e823; rw [b823]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e277 : p = 277
    · subst e277; rw [b277]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e277]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      obtain rfl : p = 823 := S2 103 (by norm_num) (by norm_num) (by decide) p hp 823 h823 hd (by norm_num)
      rw [b103, b823]; norm_num
    by_cases e823 : c = 823
    · subst e823
      have hge : 228793 ≤ p := R823_139 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b823]; exact step_ge (t := 228793) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    by_cases e277 : c = 277
    · subst e277
      have hge : 77005 ≤ p := R277_no8863 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
        (fun h => h8863 (h ▸ hp))
      rw [b277]; exact step_ge (t := 77005) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e277) hne
  · rw [b3, b7, b31, b127, b8191, b277]; norm_num
  · rw [b3, b7, b31, b127, b8191, b277]; norm_num

private theorem case3_iva_139_8863_no16381 {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ ({139} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧ ({139} : Finset ℕ).card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({139} : Finset ℕ))
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → 277 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({139} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100066 / 100000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∈ P)
    (h8863 : 8863 ∈ P) (h16381 : 16381 ∉ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
  have h127 : 127 ∉ P := not_mem_127 hP hN hK hKK.1 E h3 h5 h7 h13 h103
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792)))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))) else
      if p = 103 then 104 / 103 * (824 / 823 * (228794 / 228792)) else
      if p = 823 then 824 / 823 * (228794 / 228792) else
      if p = 31 then 1 else if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (262112 / 262110) else
      if p = 277 then 278 / 277 * (8864 / 8863 * (2463914 / 2463912)) else
      if p = 8863 then 8864 / 8863 * (2463914 / 2463912) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792)))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 823 * (228794 / 228792)) := by rw [hβ]; norm_num
  have b823 : β 823 = 824 / 823 * (228794 / 228792) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (262112 / 262110) := by rw [hβ]; norm_num
  have b277 : β 277 = 278 / 277 * (8864 / 8863 * (2463914 / 2463912)) := by rw [hβ]; norm_num
  have b8863 : β 8863 = 8864 / 8863 * (2463914 / 2463912) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 →
      c ≠ 8191 → c ≠ 277 → c ≠ 8863 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e823 e31 e127 e8191 e277 e8863 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823,
        if_neg e31, if_neg e127, if_neg e8191, if_neg e277, if_neg e8863]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e823 : p = 823
    · subst e823; rw [b823]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e277 : p = 277
    · subst e277; rw [b277]; norm_num
    by_cases e8863 : p = 8863
    · subst e8863; rw [b8863]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e8191 e277 e8863]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      obtain rfl : p = 823 := S2 103 (by norm_num) (by norm_num) (by decide) p hp 823 h823 hd (by norm_num)
      rw [b103, b823]; norm_num
    by_cases e823 : c = 823
    · subst e823
      have hge : 228793 ≤ p := R823_139 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b823]; exact step_ge (t := 228793) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      have hge : 262111 ≤ p := R8191_no16381 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
        (fun h => h16381 (h ▸ hp))
      rw [b8191]; exact step_ge (t := 262111) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e277 : c = 277
    · subst e277
      obtain rfl : p = 8863 := S2 277 (by norm_num) (by norm_num) (by decide) p hp 8863 h8863 hd (by norm_num)
      rw [b277, b8863]; norm_num
    by_cases e8863 : c = 8863
    · subst e8863
      have hge : 2463913 ≤ p := R8863_139 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b8863]; exact step_ge (t := 2463913) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e8191 e277 e8863) hne
  · rw [b3, b7, b31, b127, b8191, b277]; norm_num
  · rw [b3, b7, b31, b127, b8191, b277]; norm_num

private theorem case3_iva_139_8863_16381 {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ ({139} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧ ({139} : Finset ℕ).card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({139} : Finset ℕ))
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → 277 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({139} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100066 / 100000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∈ P)
    (h8863 : 8863 ∈ P) (h16381 : 16381 ∈ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
  have h127 : 127 ∉ P := not_mem_127 hP hN hK hKK.1 E h3 h5 h7 h13 h103
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792)))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))) else
      if p = 103 then 104 / 103 * (824 / 823 * (228794 / 228792)) else
      if p = 823 then 824 / 823 * (228794 / 228792) else
      if p = 31 then 1 else if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (4553918 / 4553916)) else
      if p = 16381 then 16382 / 16381 * (4553918 / 4553916) else
      if p = 277 then 278 / 277 * (8864 / 8863 * (2463914 / 2463912)) else
      if p = 8863 then 8864 / 8863 * (2463914 / 2463912) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792)))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (228794 / 228792))) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 823 * (228794 / 228792)) := by rw [hβ]; norm_num
  have b823 : β 823 = 824 / 823 * (228794 / 228792) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (4553918 / 4553916)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (4553918 / 4553916) := by rw [hβ]; norm_num
  have b277 : β 277 = 278 / 277 * (8864 / 8863 * (2463914 / 2463912)) := by rw [hβ]; norm_num
  have b8863 : β 8863 = 8864 / 8863 * (2463914 / 2463912) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 →
      c ≠ 8191 → c ≠ 16381 → c ≠ 277 → c ≠ 8863 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e823 e31 e127 e8191 e16381 e277 e8863 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823,
        if_neg e31, if_neg e127, if_neg e8191, if_neg e16381, if_neg e277, if_neg e8863]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e823 : p = 823
    · subst e823; rw [b823]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e277 : p = 277
    · subst e277; rw [b277]; norm_num
    by_cases e8863 : p = 8863
    · subst e8863; rw [b8863]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e8191 e16381 e277 e8863]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      obtain rfl : p = 823 := S2 103 (by norm_num) (by norm_num) (by decide) p hp 823 h823 hd (by norm_num)
      rw [b103, b823]; norm_num
    by_cases e823 : c = 823
    · subst e823
      have hge : 228793 ≤ p := R823_139 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b823]; exact step_ge (t := 228793) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191
    · subst e8191
      obtain rfl : p = 16381 := S2 8191 (by norm_num) (by norm_num) (by decide) p hp 16381 h16381 hd (by norm_num)
      rw [b8191, b16381]; norm_num
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 4553917 ≤ p := R16381_139 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b16381]; exact step_ge (t := 4553917) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e277 : c = 277
    · subst e277
      obtain rfl : p = 8863 := S2 277 (by norm_num) (by norm_num) (by decide) p hp 8863 h8863 hd (by norm_num)
      rw [b277, b8863]; norm_num
    by_cases e8863 : c = 8863
    · subst e8863
      have hge : 2463913 ≤ p := R8863_139 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b8863]; exact step_ge (t := 2463913) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e8191 e16381 e277 e8863) hne
  · rw [b3, b7, b31, b127, b8191, b277]; norm_num
  · rw [b3, b7, b31, b127, b8191, b277]; norm_num

-- Remaining case3_iva subcases for z = 157 (7, 13, 103, 823 in P).
private theorem case3_iva_157_no2503 {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ ({157} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧ ({157} : Finset ℕ).card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({157} : Finset ℕ))
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → 313 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({157} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100050 / 100000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∈ P)
    (h2503 : 2503 ∉ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
  have h127 : 127 ∉ P := not_mem_127 hP hN hK hKK.1 E h3 h5 h7 h13 h103
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (258422 / 258420)))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (258422 / 258420))) else
      if p = 103 then 104 / 103 * (824 / 823 * (258422 / 258420)) else
      if p = 823 then 824 / 823 * (258422 / 258420) else
      if p = 31 then 1 else if p = 127 then 1 else
      if p = 313 then 314 / 313 * (40064 / 40062) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (258422 / 258420)))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (258422 / 258420))) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 823 * (258422 / 258420)) := by rw [hβ]; norm_num
  have b823 : β 823 = 824 / 823 * (258422 / 258420) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8190 := by rw [hβ]; norm_num
  have b313 : β 313 = 314 / 313 * (40064 / 40062) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 →
      c ≠ 313 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e823 e31 e127 e313 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823,
        if_neg e31, if_neg e127, if_neg e313]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e823 : p = 823
    · subst e823; rw [b823]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e313 : p = 313
    · subst e313; rw [b313]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e313]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      obtain rfl : p = 823 := S2 103 (by norm_num) (by norm_num) (by decide) p hp 823 h823 hd (by norm_num)
      rw [b103, b823]; norm_num
    by_cases e823 : c = 823
    · subst e823
      have hge : 258421 ≤ p := R823_157 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b823]; exact step_ge (t := 258421) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    by_cases e313 : c = 313
    · subst e313
      have hge : 40063 ≤ p := R313_no2503 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
        (fun h => h2503 (h ▸ hp))
      rw [b313]; exact step_ge (t := 40063) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e313) hne
  · rw [b3, b7, b31, b127, b8191, b313]; norm_num
  · rw [b3, b7, b31, b127, b8191, b313]; norm_num

private theorem case3_iva_157_2503 {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ ({157} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧ ({157} : Finset ℕ).card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ ({157} : Finset ℕ))
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P → 313 ∉ L →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({157} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100050 / 100000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (h4 : m % 4 = 2) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h823 : 823 ∈ P)
    (h2503 : 2503 ∈ P) : False := by
  obtain ⟨h5, h3, T3, T5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.case3_pre hP hN hK E h4
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have h31 : 31 ∉ P := not_mem_31 hP hN hK hKK.1 E h3 h5 h7 h13
  have h127 : 127 ∉ P := not_mem_127 hP hN hK hKK.1 E h3 h5 h7 h13 h103
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
      if p = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (258422 / 258420)))) else
      if p = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (258422 / 258420))) else
      if p = 103 then 104 / 103 * (824 / 823 * (258422 / 258420)) else
      if p = 823 then 824 / 823 * (258422 / 258420) else
      if p = 31 then 1 else if p = 127 then 1 else
      if p = 313 then 314 / 313 * (2504 / 2503 * (20024 / 20022)) else
      if p = 2503 then 2504 / 2503 * (20024 / 20022) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (258422 / 258420)))) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (258422 / 258420))) := by rw [hβ]; norm_num
  have b103 : β 103 = 104 / 103 * (824 / 823 * (258422 / 258420)) := by rw [hβ]; norm_num
  have b823 : β 823 = 824 / 823 * (258422 / 258420) := by rw [hβ]; norm_num
  have b31 : β 31 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8190 := by rw [hβ]; norm_num
  have b313 : β 313 = 314 / 313 * (2504 / 2503 * (20024 / 20022)) := by rw [hβ]; norm_num
  have b2503 : β 2503 = 2504 / 2503 * (20024 / 20022) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 →
      c ≠ 313 → c ≠ 2503 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e13 e103 e823 e31 e127 e313 e2503 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823,
        if_neg e31, if_neg e127, if_neg e313, if_neg e2503]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13
    · subst e13; rw [b13]; norm_num
    by_cases e103 : p = 103
    · subst e103; rw [b103]; norm_num
    by_cases e823 : p = 823
    · subst e823; rw [b823]; norm_num
    by_cases e31 : p = 31
    · subst e31; exact absurd hp h31
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    by_cases e313 : p = 313
    · subst e313; rw [b313]; norm_num
    by_cases e2503 : p = 2503
    · subst e2503; rw [b2503]; norm_num
    rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e313 e2503]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_leaf_q0 hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5; exact absurd hd (T5 p hp)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 13 := S2 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
      rw [b7, b13]; norm_num
    by_cases e13 : c = 13
    · subst e13
      obtain rfl : p = 103 := S2 13 (by norm_num) (by norm_num) (by decide) p hp 103 h103 hd (by norm_num)
      rw [b13, b103]; norm_num
    by_cases e103 : c = 103
    · subst e103
      obtain rfl : p = 823 := S2 103 (by norm_num) (by norm_num) (by decide) p hp 823 h823 hd (by norm_num)
      rw [b103, b823]; norm_num
    by_cases e823 : c = 823
    · subst e823
      have hge : 258421 ≤ p := R823_157 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b823]; exact step_ge (t := 258421) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31; exact absurd hc h31
    by_cases e127 : c = 127
    · subst e127; exact absurd hc h127
    by_cases e313 : c = 313
    · subst e313
      obtain rfl : p = 2503 := S2 313 (by norm_num) (by norm_num) (by decide) p hp 2503 h2503 hd (by norm_num)
      rw [b313, b2503]; norm_num
    by_cases e2503 : c = 2503
    · subst e2503
      have hge : 20023 ≤ p := R2503_157 (hP p hp).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
      rw [b2503]; exact step_ge (t := 20023) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e313 e2503) hne
  · rw [b3, b7, b31, b127, b8191, b313]; norm_num
  · rw [b3, b7, b31, b127, b8191, b313]; norm_num

-- Leaf mass after removing q0 = 2*z - 1 via zleaf_mass (J = 3, X = 10^6).
private theorem zmass_erase {z q0 X : ℕ} {R : ℚ} (hz : 4 ≤ z) (hX : 4 ≤ X) (hq0p : q0.Prime)
    (hq0eq : q0 + 1 = 2 * z) (T' : Finset ℕ) (hq0T : q0 ∉ T')
    (hT : ∀ q k j : ℕ, q.Prime → 1 ≤ k → 1 ≤ j → j < 3 → q < X → q + 1 = 2 ^ k * z ^ j →
      q ∈ insert q0 T')
    (hT2 : ∀ q ∈ insert q0 T', 2 ≤ q)
    (hfin : (1 + 1 / ((z : ℚ)) ^ 2) * ((∏ q ∈ T', (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
      ((((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ 3 * ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)))) ≤ R)
    (L : Finset ℕ) (hq0L : q0 ∉ L)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ R := by
  have hL' : ∀ q ∈ insert q0 L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hq0p, 1, 1, le_refl 1, le_refl 1, by simpa using hq0eq⟩
    · exact hL q hq
  have hm := zleaf_mass (z := z) (X := X) (J := 3) hz hX (by norm_num)
    (insert q0 T') hT hT2 (insert q0 L) hL'
  rw [Finset.prod_insert hq0L, Finset.prod_insert hq0T, mul_assoc] at hm
  have hq0pos : (0 : ℚ) < ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
    have : (2 : ℚ) ≤ q0 := by exact_mod_cast hq0p.two_le
    exact div_pos (by linarith) (by linarith)
  have hle : ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ q ∈ T', (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
      ((((X : ℚ) + 1) / ((X : ℚ) - 3)) ^ 3 * ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3))) :=
    le_of_mul_le_mul_left hm hq0pos
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hfin

private theorem rest_mass_139 (L : Finset ℕ) (h277 : 277 ∉ L)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 139 ^ j) :
    (1 + 1 / (((139 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100066 / 100000 := by
  refine zmass_erase (z := 139) (q0 := 277) (X := 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ({4447, 17791, 71167, 618271} : Finset ℕ) (by decide) ?_ ?_ ?_ L h277 hL
  · intro q k j hq hk hj hj3 hqX he
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · rw [pow_one] at he
      have hk13 : k < 13 := by
        by_contra hcon
        have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq_eq : q = 2 ^ k * 139 - 1 := by omega
      subst hq_eq
      interval_cases k <;> first | (norm_num [Finset.mem_insert, Finset.mem_singleton]; done) | (norm_num at hq)
    · have h139 : (139 : ℕ) ^ 2 = 19321 := by norm_num
      rw [h139] at he
      have hk6 : k < 6 := by
        by_contra hcon
        have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq_eq : q = 2 ^ k * 19321 - 1 := by omega
      subst hq_eq
      interval_cases k <;> first | (norm_num [Finset.mem_insert, Finset.mem_singleton]; done) | (norm_num at hq)
  · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
  · norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

private theorem rest_mass_157 (L : Finset ℕ) (h313 : 313 ∉ L)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 157 ^ j) :
    (1 + 1 / (((157 : ℕ) : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100050 / 100000 := by
  refine zmass_erase (z := 157) (q0 := 313) (X := 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ({5023, 49297} : Finset ℕ) (by decide) ?_ ?_ ?_ L h313 hL
  · intro q k j hq hk hj hj3 hqX he
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · rw [pow_one] at he
      have hk13 : k < 13 := by
        by_contra hcon
        have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq_eq : q = 2 ^ k * 157 - 1 := by omega
      subst hq_eq
      interval_cases k <;> first | (norm_num [Finset.mem_insert, Finset.mem_singleton]; done) | (norm_num at hq)
    · have h157 : (157 : ℕ) ^ 2 = 24649 := by norm_num
      rw [h157] at he
      have hk6 : k < 6 := by
        by_contra hcon
        have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq_eq : q = 2 ^ k * 24649 - 1 := by omega
      subst hq_eq
      interval_cases k <;> first | (norm_num [Finset.mem_insert, Finset.mem_singleton]; done) | (norm_num at hq)
  · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
  · norm_num [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]

theorem le_nineteen_139 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 139) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hcon h4
  have hm : 20 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz : Nat.Prime 139 := by norm_num
  have hz2 : (139 : ℕ) ≠ 2 := by norm_num
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : 139 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization 139 :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS 139).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({139} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {139}) h h2 hs'
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 139 ^ n.factorization 139 → c ∈ ({139} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hpow : (139 : ℚ) ^ 2 ≤ (139 : ℚ) ^ n.factorization 139 :=
    pow_le_pow_right₀ (by norm_num) hze
  have hpow0 : (0 : ℚ) < (139 : ℚ) ^ 2 := by positivity
  have hratio : ((1 + 139 ^ n.factorization 139 : ℕ) : ℚ) / ((139 ^ n.factorization 139 : ℕ) : ℚ) ≤
      1 + 1 / (((139 : ℕ) : ℚ)) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / (139 : ℚ) ^ 2 * (139 : ℚ) ^ n.factorization 139 ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    have h2' : (1 + 1 / (139 : ℚ) ^ 2) * (139 : ℚ) ^ n.factorization 139 =
        (139 : ℚ) ^ n.factorization 139 + 1 / (139 : ℚ) ^ 2 * (139 : ℚ) ^ n.factorization 139 := by ring
    linarith
  have hN : ∀ y ∈ ({139} : Finset ℕ), y.Prime ∧ 128 ≤ y ∧ ({139} : Finset ℕ).card + 3 ≤ y := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact ⟨hz, by norm_num, by rw [Finset.card_singleton]; omega⟩
  have hKK : 139 ^ n.factorization 139 ≤ 1 + 139 ^ n.factorization 139 ∧
      ∀ L : Finset ℕ, L ⊆ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ)) →
        277 ∉ L →
        (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({139} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
        ((1 + 139 ^ n.factorization 139 : ℕ) : ℚ) / ((139 ^ n.factorization 139 : ℕ) : ℚ) *
          ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100066 / 100000 := by
    refine ⟨Nat.le_add_left _ _, fun L hLP h277 hL => ?_⟩
    have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 139 ^ j := fun q hq =>
      zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
      (rest_mass_139 L h277 (fun q hq => ⟨hLp q hq, hform q hq⟩))
  have hR277 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ)), 277 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({139} : Finset ℕ) → c' ∣ p + 1 → 277 ≤ c') → 8863 ≤ p :=
    fun p hp hd hmin => R277_simple (hP p hp).1 hd
      (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
  by_cases h13 : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ))
  · have h7 : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ)) :=
      (facts hP hK E).1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    by_cases h103 : 103 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ))
    · by_cases h823 : 823 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ))
      · by_cases h8191 : 8191 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ))
        · by_cases h8863 : 8863 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ))
          · by_cases h16381 : 16381 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({139} : Finset ℕ))
            · exact case3_iva_139_8863_16381 hP hN hK hKK E hm h4 h7 h13 h103 h823 h8863 h16381
            · exact case3_iva_139_8863_no16381 hP hN hK hKK E hm h4 h7 h13 h103 h823 h8863 h16381
          · exact case3_iva_139_no8863 hP hN hK hKK E hm h4 h7 h13 h103 h823 h8863
        · exact case3_iva_139_no8191 hP hN hK hKK E hm h4 h7 h13 h103 h823 h8191
      · exact case3_ivb_q0 (q0 := 277) (t0 := 8863) hP hN hK hKK E hm h4 h7 h13 h103 h823
          (by decide) (by norm_num) (by norm_num) hR277 (by norm_num)
    · exact case3_iii_q0 (q0 := 277) (t0 := 8863) hP hN hK hKK E hm h4 h7 h13 h103
        (by decide) (by norm_num) (by norm_num) hR277 (by norm_num)
  · exact case3_ii_q0 (q0 := 277) (t0 := 8863) hP hN hK hKK E hm h4 h13
      (by decide) (by norm_num) (by norm_num) hR277 (by norm_num)

theorem le_nineteen_157 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 157) (h4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 19 := by
  by_contra hcon
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hcon h4
  have hm : 20 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz : Nat.Prime 157 := by norm_num
  have hz2 : (157 : ℕ) ≠ 2 := by norm_num
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : 157 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization 157 :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS 157).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({157} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {157}) h h2 hs'
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 157 ^ n.factorization 157 → c ∈ ({157} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hpow : (157 : ℚ) ^ 2 ≤ (157 : ℚ) ^ n.factorization 157 :=
    pow_le_pow_right₀ (by norm_num) hze
  have hpow0 : (0 : ℚ) < (157 : ℚ) ^ 2 := by positivity
  have hratio : ((1 + 157 ^ n.factorization 157 : ℕ) : ℚ) / ((157 ^ n.factorization 157 : ℕ) : ℚ) ≤
      1 + 1 / (((157 : ℕ) : ℚ)) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / (157 : ℚ) ^ 2 * (157 : ℚ) ^ n.factorization 157 ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    have h2' : (1 + 1 / (157 : ℚ) ^ 2) * (157 : ℚ) ^ n.factorization 157 =
        (157 : ℚ) ^ n.factorization 157 + 1 / (157 : ℚ) ^ 2 * (157 : ℚ) ^ n.factorization 157 := by ring
    linarith
  have hN : ∀ y ∈ ({157} : Finset ℕ), y.Prime ∧ 128 ≤ y ∧ ({157} : Finset ℕ).card + 3 ≤ y := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    exact ⟨hz, by norm_num, by rw [Finset.card_singleton]; omega⟩
  have hKK : 157 ^ n.factorization 157 ≤ 1 + 157 ^ n.factorization 157 ∧
      ∀ L : Finset ℕ, L ⊆ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ)) →
        313 ∉ L →
        (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({157} : Finset ℕ)) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
        ((1 + 157 ^ n.factorization 157 : ℕ) : ℚ) / ((157 ^ n.factorization 157 : ℕ) : ℚ) *
          ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 100050 / 100000 := by
    refine ⟨Nat.le_add_left _ _, fun L hLP h313 hL => ?_⟩
    have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 157 ^ j := fun q hq =>
      zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
      (rest_mass_157 L h313 (fun q hq => ⟨hLp q hq, hform q hq⟩))
  have hR313 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ)), 313 ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({157} : Finset ℕ) → c' ∣ p + 1 → 313 ≤ c') → 2503 ≤ p :=
    fun p hp hd hmin => R313_simple (hP p hp).1 hd
      (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm => hne' (Finset.mem_singleton.mp hm)) h3)
  by_cases h13 : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ))
  · have h7 : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ)) :=
      (facts hP hK E).1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    by_cases h103 : 103 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ))
    · by_cases h823 : 823 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ))
      · by_cases h2503 : 2503 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({157} : Finset ℕ))
        · exact case3_iva_157_2503 hP hN hK hKK E hm h4 h7 h13 h103 h823 h2503
        · exact case3_iva_157_no2503 hP hN hK hKK E hm h4 h7 h13 h103 h823 h2503
      · exact case3_ivb_q0 (q0 := 313) (t0 := 2503) hP hN hK hKK E hm h4 h7 h13 h103 h823
          (by decide) (by norm_num) (by norm_num) hR313 (by norm_num)
    · exact case3_iii_q0 (q0 := 313) (t0 := 2503) hP hN hK hKK E hm h4 h7 h13 h103
        (by decide) (by norm_num) (by norm_num) hR313 (by norm_num)
  · exact case3_ii_q0 (q0 := 313) (t0 := 2503) hP hN hK hKK E hm h4 h13
      (by decide) (by norm_num) (by norm_num) hR313 (by norm_num)

end Erdos1052H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H2_R1.H2 := by
  refine ⟨19, fun n h z hz hS h4 _ _ _ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Erdos1052H2.le_nineteen_139 h hS h4
  · exact Erdos1052H2.le_nineteen_157 h hS h4
