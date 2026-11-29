import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3
import Mathlib

/-!
# Elimination of 21 of 27 primes in R3.H2.R3.H2 (z % 3 = 2, 11 <= z <= 257, m % 4 = 2)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H2` from all 27 primes
`z ∈ [11, 257]` with `z % 3 = 2` to only the 6 Sylvester-core primes `{11, 17, 23, 41, 53, 83}`,
split into three two-prime hypotheses (`H1: z = 11 ∨ z = 17`, `H2: z = 23 ∨ z = 41`,
`H3: z = 53 ∨ z = 83`).

All 21 eliminated primes (`29, 47, 59, 71, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179,
191, 197, 227, 233, 239, 251, 257`) close for `22 ≤ padicValNat 2 n` via a single uniform
4-branch Mersenne weight theorem (`13 ∉ P`, `13 ∈ P ∧ 103 ∉ P`, `13, 103 ∈ P ∧ 823 ∉ P`,
`13, 103, 823 ∈ P`) with `8191` separated from the Mersenne tail (`32768 / 32767`),
`4 ∣ e` whenever `z % 5 ∈ {2, 3}`, and at most one `z`-leaf chain push.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H2
-- Credit: @jack-uf

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H2_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mersenne_small tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen zleaf_bound
  fiber_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem balance_q {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * ((1 + z ^ e : ℕ) : ℚ) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * ((z ^ e : ℕ) : ℚ) * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
  have eprod : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [eprod]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem lower_kill {m e z : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False := by
  have hb := balance_q hP hz E
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have ht : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
  have hzq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hK : (1 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]
    linarith
  have hP2 : (2 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := h2.trans hle
  have h3 : (1 + 1 / (2 : ℚ) ^ m) * 1 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have h4 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * 2 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    mul_le_mul_of_nonneg_left hP2 (by positivity)
  linarith

private theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have h : (2 ^ (4 * j + 2) + 1) % 5 = 0 := by
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero h

private theorem setup5 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz7 : 7 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) :
    3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP hK E
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm
  have h5P : 5 ∈ P := F2 5 (by norm_num) (by norm_num) h5z h5
  have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) h3z 5 h5P (by norm_num)
  exact ⟨h3P, h5P, F4 5 (by norm_num) (by norm_num) h5z h5,
    fun p hp h3 => F3 3 Nat.prime_three (by norm_num) h3z p hp 5 h5P h3 (by norm_num)⟩

private theorem four_dvd_of_even_not_five {z e : ℕ} (hz5 : z % 5 = 2 ∨ z % 5 = 3)
    (he : Even e) (h5 : ¬ 5 ∣ 1 + z ^ e) : 4 ∣ e := by
  rw [Nat.even_iff] at he
  by_contra h4
  apply h5
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
  have hz2 : z ^ 2 % 5 = 4 := by
    rw [pow_two, Nat.mul_mod]
    rcases hz5 with h | h <;> rw [h]
  have hz4 : z ^ 4 % 5 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Nat.pow_mod, hz2]; norm_num
  have hmod : (1 + z ^ (4 * j + 2)) % 5 = 0 := by
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod (a := z ^ 4), hz4, hz2]
    norm_num
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem kk_le_const {z e b : ℕ} (hz : 1 ≤ z) (he : b ≤ e) :
    ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ (1 + (z : ℚ) ^ b) / (z : ℚ) ^ b := by
  have hab : z ^ b ≤ z ^ e := Nat.pow_le_pow_right hz he
  have ha0 : 0 < z ^ b := pow_pos hz b
  have hab' : ((z ^ b : ℕ) : ℚ) ≤ ((z ^ e : ℕ) : ℚ) := by exact_mod_cast hab
  have ha0' : (0 : ℚ) < ((z ^ b : ℕ) : ℚ) := by exact_mod_cast ha0
  have hcast : ((z ^ b : ℕ) : ℚ) = (z : ℚ) ^ b := by push_cast; rfl
  rw [← hcast, div_le_div_iff₀ (lt_of_lt_of_le ha0' hab') ha0', Nat.cast_add, Nat.cast_one]
  linarith

private theorem step_ge {c t p : ℕ} {wp bc : ℚ} (ht : 2 ≤ t) (htp : t ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti ht htp)) (by positivity)).trans hw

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
      obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp hq
      exact ⟨h1', by omega⟩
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

private theorem child_cases_z {z N c : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N ∨ 2 * c * z ∣ N := by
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
      have h' := hqo; rw [h] at h'; exact hodd h'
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
      have hzk : z ∣ k := hqz ▸ hqo.trans hok
      have hz2 : z ≠ 2 := hqz ▸ hq2
      have hzp : z.Prime := hqz ▸ hq
      have hcop2z : Nat.Coprime 2 z := (Nat.coprime_primes Nat.prime_two hzp).mpr (Ne.symm hz2)
      have h2zk : 2 * z ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2z h2k hzk
      have hmuld : c * (2 * z) ∣ c * k := Nat.mul_dvd_mul_left c h2zk
      have heq : 2 * c * z = c * (2 * z) := by ring
      rwa [heq]
    · left
      have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
        hmin _ hq hq2 hqz ((hqo.trans hok).mul_left c)
      have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
      calc 2 * c * c = c * (2 * c) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o

set_option maxHeartbeats 800000 in
private theorem R61_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 61 ≤ c') :
    487 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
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
      have h2' : 61 * 2 ^ 3 ≤ 61 * 2 ^ i := Nat.mul_le_mul_left 61 h1
      omega
    have hp_eq : p = 61 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 11 ⟨11, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨81, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 61 * 29 ≤ 2 * 61 * z := Nat.mul_le_mul_left (2 * 61) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R127_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 127 ≤ c') :
    7365 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 127 * 2 ^ 6 ≤ 127 * 2 ^ i := Nat.mul_le_mul_left 127 h1
      omega
    have hp_eq : p = 127 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 11 ⟨23, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨169, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨203, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨677, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 17 ⟨239, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 127 * 29 ≤ 2 * 127 * z := Nat.mul_le_mul_left (2 * 127) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R103_no823_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 103 ≤ c') (hne0 : p ≠ 823) :
    5973 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 103 * 2 ^ 6 ≤ 103 * 2 ^ i := Nat.mul_le_mul_left 103 h1
      omega
    have hp_eq : p = 103 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨41, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨137, by omega⟩ with h | h <;> omega
    · rw [hp_eq] at hne0; norm_num at hne0
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨549, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨659, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 103 * 29 ≤ 2 * 103 * z := Nat.mul_le_mul_left (2 * 103) hz
    clear h hz h2 hp2 hne0; omega

set_option maxHeartbeats 800000 in
private theorem R823_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 823 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 823 ≤ c') :
    47733 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 823 * 2 ^ 6 ≤ 823 * 2 ^ i := Nat.mul_le_mul_left 823 h1
      omega
    have hp_eq : p = 823 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨329, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1097, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 29 ⟨227, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨4389, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨5267, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 823 * 29 ≤ 2 * 823 * z := Nat.mul_le_mul_left (2 * 823) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R8191_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 8191 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 8191 ≤ c') :
    16381 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 1 := by
      by_contra hcon
      have h1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 8191 * 2 ^ 1 ≤ 8191 * 2 ^ i := Nat.mul_le_mul_left 8191 h1
      omega
    have hp_eq : p = 8191 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i

  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 8191 * 29 ≤ 2 * 8191 * z := Nat.mul_le_mul_left (2 * 8191) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R463_z {z p : ℕ} (hz : 29 ≤ z) (hp : p.Prime) (hd : 463 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 463 ≤ c') :
    26853 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 463 * 2 ^ 6 ≤ 463 * 2 ^ i := Nat.mul_le_mul_left 463 h1
      omega
    have hp_eq : p = 463 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨185, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨617, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 7 ⟨529, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨2469, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨2963, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 463 * 29 ≤ 2 * 463 * z := Nat.mul_le_mul_left (2 * 463) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R751_z {z p : ℕ} (hz : 47 ≤ z) (hp : p.Prime) (hd : 751 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 751 ≤ c') :
    6007 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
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
      have h2' : 751 * 2 ^ 3 ≤ 751 * 2 ^ i := Nat.mul_le_mul_left 751 h1
      omega
    have hp_eq : p = 751 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 19 ⟨79, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1001, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 751 * 47 ≤ 2 * 751 * z := Nat.mul_le_mul_left (2 * 751) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R283_z {z p : ℕ} (hz : 71 ≤ z) (hp : p.Prime) (hd : 283 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 283 ≤ c') :
    40185 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 8 := by
      by_contra hcon
      have h1 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 283 * 2 ^ 8 ≤ 283 * 2 ^ i := Nat.mul_le_mul_left 283 h1
      omega
    have hp_eq : p = 283 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨113, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨377, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 31 ⟨73, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1509, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨1811, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨6037, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 11 ⟨3293, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 283 * 71 ≤ 2 * 283 * z := Nat.mul_le_mul_left (2 * 283) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R523_z {z p : ℕ} (hz : 131 ≤ z) (hp : p.Prime) (hd : 523 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 523 ≤ c') :
    66943 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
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
      have h2' : 523 * 2 ^ 7 ≤ 523 * 2 ^ i := Nat.mul_le_mul_left 523 h1
      omega
    have hp_eq : p = 523 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨209, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨697, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 47 ⟨89, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨2789, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨3347, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨11157, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 523 * 131 ≤ 2 * 523 * z := Nat.mul_le_mul_left (2 * 523) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R547_z {z p : ℕ} (hz : 137 ≤ z) (hp : p.Prime) (hd : 547 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 547 ≤ c') :
    1093 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 1 := by
      by_contra hcon
      have h1 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 547 * 2 ^ 1 ≤ 547 * 2 ^ i := Nat.mul_le_mul_left 547 h1
      omega
    have hp_eq : p = 547 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i

  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 547 * 137 ≤ 2 * 547 * z := Nat.mul_le_mul_left (2 * 547) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R691_no1381_z {z p : ℕ} (hz : 173 ≤ z) (hp : p.Prime) (hd : 691 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 691 ≤ c') (hne0 : p ≠ 1381) :
    5527 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt hne0
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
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
      have h2' : 691 * 2 ^ 3 ≤ 691 * 2 ^ i := Nat.mul_le_mul_left 691 h1
      omega
    have hp_eq : p = 691 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · rw [hp_eq] at hne0; norm_num at hne0
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨921, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2 hne0; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 691 * 173 ≤ 2 * 691 * z := Nat.mul_le_mul_left (2 * 691) hz
    clear h hz h2 hp2 hne0; omega

set_option maxHeartbeats 800000 in
private theorem R1381_z {z p : ℕ} (hz : 173 ≤ z) (hp : p.Prime) (hd : 1381 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 1381 ≤ c') :
    11047 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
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
      have h2' : 1381 * 2 ^ 3 ≤ 1381 * 2 ^ i := Nat.mul_le_mul_left 1381 h1
      omega
    have hp_eq : p = 1381 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 11 ⟨251, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1841, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 1381 * 173 ≤ 2 * 1381 * z := Nat.mul_le_mul_left (2 * 1381) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R787_z {z p : ℕ} (hz : 197 ≤ z) (hp : p.Prime) (hd : 787 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 787 ≤ c') :
    25183 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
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
      have h2' : 787 * 2 ^ 5 ≤ 787 * 2 ^ i := Nat.mul_le_mul_left 787 h1
      omega
    have hp_eq : p = 787 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 11 ⟨143, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1049, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨1259, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨4197, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 787 * 197 ≤ 2 * 787 * z := Nat.mul_le_mul_left (2 * 787) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R907_z {z p : ℕ} (hz : 227 ≤ z) (hp : p.Prime) (hd : 907 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ z → c' ∣ p + 1 → 907 ≤ c') :
    29023 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hz hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_z (z := z) (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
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
      have h2' : 907 * 2 ^ 5 ≤ 907 * 2 ^ i := Nat.mul_le_mul_left 907 h1
      omega
    have hp_eq : p = 907 * 2 ^ i - 1 := by omega
    clear hz hlt hi h2 hp2
    interval_cases i
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 7 ⟨259, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨1209, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 5 ⟨1451, by omega⟩ with h | h <;> omega
    · norm_num at hp_eq; rcases hp.eq_one_or_self_of_dvd 3 ⟨4837, by omega⟩ with h | h <;> omega
  · clear hz h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    have h2cz : 2 * 907 * 227 ≤ 2 * 907 * z := Nat.mul_le_mul_left (2 * 907) hz
    clear h hz h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R7_no13 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) (h49 : ¬ 7 * 7 ∣ p + 1)
    (hne : p ≠ 13) : 223 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk_ub : k < 32 := by omega
  have hp_eq : p = 7 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h13; rw [hk]; norm_num; done)
    | (exfalso; apply h49; rw [hk]; norm_num; done)
    | (rw [hp_eq] at hp; norm_num at hp; done)

set_option maxHeartbeats 800000 in
private theorem R13_no103 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1)
    (h17 : ¬ 17 ∣ p + 1) (h43 : ¬ 43 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hne : p ≠ 103) : 1663 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd h3 h5 h7 h11 h17 h43 hsq hne hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h26 : 26 ∣ p + 1 :=
    (show (26 : ℕ) = 2 * 13 by norm_num) ▸ Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 hd
  obtain ⟨k, hk⟩ := h26
  have hk_ub : k < 64 := by omega
  have hp_eq : p = 26 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h7; rw [hk]; norm_num; done)
    | (exfalso; apply h11; rw [hk]; norm_num; done)
    | (exfalso; apply h17; rw [hk]; norm_num; done)
    | (exfalso; apply h43; rw [hk]; norm_num; done)
    | (exfalso; apply hsq; rw [hk]; norm_num; done)
    | (rw [hp_eq] at hp; norm_num at hp; done)

set_option maxHeartbeats 800000 in
private theorem R31_no61 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1)
    (hne : p ≠ 61) : 991 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hk_ub : k < 32 := by omega
  have hp_eq : p = 31 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h5; rw [hk]; norm_num; done)
    | (exfalso; apply h7; rw [hk]; norm_num; done)
    | (exfalso; apply h13; rw [hk]; norm_num; done)
    | (rw [hp_eq] at hp; norm_num at hp; done)

private theorem master_z_q0 {m e z q0 : ℕ} {P : Finset ℕ} {Z_rest K_ub : ℚ}
    (hz : z.Prime) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m)
    (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 ∧ 1 ≤ β 8191 ∧ 1 ≤ β q0)
    (hZrest : ∀ L : Finset ℕ, L ⊆ P →
      (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) →
      ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Z_rest)
    (hKub : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ K_ub)
    (hfin : (4194305 / 4194304 : ℚ) * (K_ub *
      (((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) * (β q0 * Z_rest))) < 2) :
    False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos hz.pos e) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767) :=
    mersenne_bound5 β _ (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, hBq x (Finset.mem_filter.mp hx).1⟩)
      ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩
  have hZq0 : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0), β x ≤ β q0 := by
    have hsub : (L.filter (fun x => z ∣ x + 1)).filter (fun x => x = q0) ⊆ ({q0} : Finset ℕ) :=
      fun x hx => by rw [Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by rw [Finset.mem_singleton.mp hx]; exact h1.2.2.2.2.2)
    rwa [Finset.prod_singleton] at h
  have hZrest_le : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0), β x ≤ Z_rest := by
    have hle : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0), β x ≤
        ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0),
          (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
        (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    exact hle.trans (hZrest L hLP hleaf)
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤ β q0 * Z_rest := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
      (fun x => x = q0) β]
    refine mul_le_mul hZq0 hZrest_le ?_ (by linarith [h1.2.2.2.2.2])
    exact Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le
  have hX : ∏ x ∈ L, β x ≤
      ((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) * (β q0 * Z_rest) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    refine mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) ?_
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2.1]
    have h8191 : (0 : ℚ) ≤ β 8191 := by linarith [h1.2.2.2.2.1]
    positivity
  have h2m : 1 + 1 / (2 : ℚ) ^ m ≤ 4194305 / 4194304 := by
    have hp22 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 22 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    norm_num at hp22 ⊢; linarith
  have hK0 : (0 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by positivity
  have hKub0 : (0 : ℚ) ≤ K_ub := hK0.trans hKub
  have hL0 : (0 : ℚ) ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hKX : (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * ∏ x ∈ L, β x ≤
      K_ub * (((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) * (β q0 * Z_rest)) :=
    mul_le_mul hKub hX hL0 hKub0
  have hprod_le : (1 + 1 / (2 : ℚ) ^ m) * ((((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * ∏ x ∈ L, β x) ≤
      (4194305 / 4194304 : ℚ) * (K_ub * (((β 3 * β 7 * β 31 * β 127 * β 8191) * (32768 / 32767)) * (β q0 * Z_rest))) :=
    mul_le_mul h2m hKX (mul_nonneg hK0 hL0) (by norm_num)
  linarith [mul_assoc (1 + 1 / (2 : ℚ) ^ m) (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) (∏ x ∈ L, β x)]

set_option maxHeartbeats 1600000 in
private theorem eliminate_m2_q01 {m e z q0 q1 : ℕ} {P : Finset ℕ} {bq0 bq1 R K_ub Z_rest : ℚ}
    (hz : z.Prime) (hz29 : 29 ≤ z) (hz3 : z % 3 = 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (hq0_disj : q0 ∉ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 8191} : Finset ℕ))
    (hq1_disj : q1 ∉ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 8191} : Finset ℕ))
    (hq01 : q0 = 2 ∨ q0 ≠ q1)
    (hbq0_B : q0 ∈ P → 1 + 1 / (q0 : ℚ) ≤ bq0 ∧ bq0 ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1))
    (hbq1_B : q1 ∈ P → 1 + 1 / (q1 : ℚ) ≤ bq1 ∧ bq1 ≤ ((q1 : ℚ) + 1) / ((q1 : ℚ) - 1))
    (hbq0_1 : 1 ≤ bq0) (hbq1_1 : 1 ≤ bq1)
    (hstep_q0 : ∀ q ∈ P, q0 ∈ P → ∀ wq : ℚ, q0 ∣ q + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ q + 1 → q0 ≤ c') →
      (q = q1 → wq = bq1) → wq ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) → (1 + 1 / (q0 : ℚ)) * wq ≤ bq0)
    (hstep_q1 : ∀ q ∈ P, q1 ∈ P → ∀ wq : ℚ, q1 ∣ q + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ q + 1 → q1 ≤ c') →
      (q = q0 → wq = bq0) → wq ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) → (1 + 1 / (q1 : ℚ)) * wq ≤ bq1)
    (hZrest : ∀ L : Finset ℕ, L ⊆ P →
      (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) →
      ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ≠ q0),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ Z_rest)
    (hKub : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ K_ub)
    (hR : R = K_ub * Z_rest)
    (hfin : (4194305 / 4194304 : ℚ) * (R * (bq0 *
      (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 *
        (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) < 2) :
    False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hZ0 : (0 : ℚ) ≤ Z_rest := by
    have h0 := hZrest ∅ (Finset.empty_subset P) (by simp)
    simp at h0; linarith
  have hK0 : (0 : ℚ) ≤ K_ub := le_trans (by positivity) hKub
  have hR0 : (0 : ℚ) ≤ R := by rw [hR]; exact mul_nonneg hK0 hZ0
  have hbq0_0 : (0 : ℚ) ≤ bq0 := by linarith
  have hq0_ne : ∀ r ∈ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 8191} : Finset ℕ), q0 ≠ r :=
    fun r hr heq => hq0_disj (heq ▸ hr)
  have hq1_ne : ∀ r ∈ ({3, 5, 7, 13, 31, 61, 103, 127, 823, 8191} : Finset ℕ), q1 ≠ r :=
    fun r hr heq => hq1_disj (heq ▸ hr)
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h11z : (11 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h13z : (13 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h17z : (17 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h31z : (31 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h103z : (103 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
  have h17 : 17 ∉ P := fun h => by have := T3 17 h (by norm_num); omega
  have h43 : 43 ∉ P := fun h => h11 (F1 11 (by norm_num) (by decide) h11z 43 h (by norm_num))
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by decide) h7z 13 h13 (by norm_num)
    have h31 : 31 ∉ P := fun h => lower_kill hP hz E (S := {3, 5, 7, 13, 31})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
      (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
    by_cases h103 : 103 ∈ P
    · have h127 : 127 ∉ P := fun h => lower_kill hP hz E (S := {3, 5, 7, 13, 103, 127})
        (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; norm_num)
      by_cases h823 : 823 ∈ P
      · -- Branch C2: 13, 103, 823 ∈ P; 31, 127 ∉ P
        obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
            if x = 3 then 8 / 5
            else if x = 5 then 6 / 5
            else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))
            else if x = 13 then 14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732)))
            else if x = 103 then 104 / 103 * (824 / 823 * (47734 / 47732))
            else if x = 823 then 824 / 823 * (47734 / 47732)
            else if x = 31 then 1
            else if x = 127 then 1
            else if x = 8191 then 8192 / 8191 * (16382 / 16380)
            else if x = q0 then bq0
            else if x = q1 then bq1
            else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
        have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
        have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
        have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732)))) := by rw [hβ]; norm_num
        have b13 : β 13 = 14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))) := by rw [hβ]; norm_num
        have b103 : β 103 = 104 / 103 * (824 / 823 * (47734 / 47732)) := by rw [hβ]; norm_num
        have b823 : β 823 = 824 / 823 * (47734 / 47732) := by rw [hβ]; norm_num
        have b31 : β 31 = 1 := by rw [hβ]; norm_num
        have b127 : β 127 = 1 := by rw [hβ]; norm_num
        have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
        have bq0e : β q0 = bq0 := by
          rw [hβ, if_neg (hq0_ne 3 (by decide)), if_neg (hq0_ne 5 (by decide)),
            if_neg (hq0_ne 7 (by decide)), if_neg (hq0_ne 13 (by decide)),
            if_neg (hq0_ne 103 (by decide)), if_neg (hq0_ne 823 (by decide)),
            if_neg (hq0_ne 31 (by decide)), if_neg (hq0_ne 127 (by decide)),
            if_neg (hq0_ne 8191 (by decide)), if_pos rfl]
        have bq1e : q1 ∈ P → β q1 = bq1 := fun hq1P => by
          have hne : q1 ≠ q0 := fun heq => by
            rcases hq01 with h2 | hne'
            · exact (hP 2 (h2 ▸ heq ▸ hq1P)).2 rfl
            · exact hne' heq.symm
          rw [hβ, if_neg (hq1_ne 3 (by decide)), if_neg (hq1_ne 5 (by decide)),
            if_neg (hq1_ne 7 (by decide)), if_neg (hq1_ne 13 (by decide)),
            if_neg (hq1_ne 103 (by decide)), if_neg (hq1_ne 823 (by decide)),
            if_neg (hq1_ne 31 (by decide)), if_neg (hq1_ne 127 (by decide)),
            if_neg (hq1_ne 8191 (by decide)), if_neg hne, if_pos rfl]
        have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ q0 → c ≠ q1 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
          fun c e3 e5 e7 e13 e103 e823 e31 e127 e8191 eq0 eq1 => by
            rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e823, if_neg e31, if_neg e127, if_neg e8191, if_neg eq0, if_neg eq1]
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
          by_cases eq0 : p = q0
          · subst eq0; rw [bq0e]; exact hbq0_B hp
          by_cases eq1 : p = q1
          · subst eq1; rw [bq1e hp]; exact hbq1_B hp
          rw [bd p e3 e5 e7 e13 e103 e823 e31 e127 e8191 eq0 eq1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
        refine master_z_q0 hz hP E hm β hB ?_ ?_ hZrest hKub ?_
        · intro q hq c hc hd hmin hne
          by_cases e3 : c = 3
          · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
          by_cases e5 : c = 5
          · subst e5; exact absurd hd (h5c q hq)
          by_cases e7 : c = 7
          · subst e7; obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) h7z q hq 13 h13 hd (by norm_num); rw [b7, b13]; norm_num
          by_cases e13 : c = 13
          · subst e13; obtain rfl : q = 103 := F3 13 (by norm_num) (by decide) h13z q hq 103 h103 hd (by norm_num); rw [b13, b103]; norm_num
          by_cases e103 : c = 103
          · subst e103; obtain rfl : q = 823 := F3 103 (by norm_num) (by decide) h103z q hq 823 h823 hd (by norm_num); rw [b103, b823]; norm_num
          by_cases e823 : c = 823
          · subst e823
            have hge : 47733 ≤ q := R823_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
            rw [b823]; exact step_ge (t := 47733) (by norm_num) hge (hB q hq).2 (by norm_num)
          by_cases e31 : c = 31
          · subst e31; exact absurd hc h31
          by_cases e127 : c = 127
          · subst e127; exact absurd hc h127
          by_cases e8191 : c = 8191
          · subst e8191
            have hge : 16381 ≤ q := R8191_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
            rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
          by_cases eq0 : c = q0
          · subst eq0; rw [bq0e]; exact hstep_q0 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq1e (h ▸ hq)) (hB q hq).2
          by_cases eq1 : c = q1
          · subst eq1; rw [bq1e hc]; exact hstep_q1 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq0e) (hB q hq).2
          exact absurd (bd c e3 e5 e7 e13 e103 e823 e31 e127 e8191 eq0 eq1) hne
        · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
        · rw [b3, b7, b31, b127, b8191, bq0e]
          calc (4194305 / 4194304 : ℚ) * (K_ub * (((8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) * (bq0 * Z_rest)))
              = (4194305 / 4194304 : ℚ) * ((K_ub * Z_rest) * (bq0 * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) := by ring
            _ < 2 := by rw [← hR]; exact hfin
      · -- Branch C1: 13, 103 ∈ P; 31, 127, 823 ∉ P
        obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
            if x = 3 then 8 / 5
            else if x = 5 then 6 / 5
            else if x = 7 then 8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972)))
            else if x = 13 then 14 / 13 * (104 / 103 * (5974 / 5972))
            else if x = 103 then 104 / 103 * (5974 / 5972)
            else if x = 31 then 1
            else if x = 127 then 1
            else if x = 8191 then 8192 / 8191 * (16382 / 16380)
            else if x = q0 then bq0
            else if x = q1 then bq1
            else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
        have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
        have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
        have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972))) := by rw [hβ]; norm_num
        have b13 : β 13 = 14 / 13 * (104 / 103 * (5974 / 5972)) := by rw [hβ]; norm_num
        have b103 : β 103 = 104 / 103 * (5974 / 5972) := by rw [hβ]; norm_num
        have b31 : β 31 = 1 := by rw [hβ]; norm_num
        have b127 : β 127 = 1 := by rw [hβ]; norm_num
        have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
        have bq0e : β q0 = bq0 := by
          rw [hβ, if_neg (hq0_ne 3 (by decide)), if_neg (hq0_ne 5 (by decide)),
            if_neg (hq0_ne 7 (by decide)), if_neg (hq0_ne 13 (by decide)),
            if_neg (hq0_ne 103 (by decide)), if_neg (hq0_ne 31 (by decide)),
            if_neg (hq0_ne 127 (by decide)), if_neg (hq0_ne 8191 (by decide)), if_pos rfl]
        have bq1e : q1 ∈ P → β q1 = bq1 := fun hq1P => by
          have hne : q1 ≠ q0 := fun heq => by
            rcases hq01 with h2 | hne'
            · exact (hP 2 (h2 ▸ heq ▸ hq1P)).2 rfl
            · exact hne' heq.symm
          rw [hβ, if_neg (hq1_ne 3 (by decide)), if_neg (hq1_ne 5 (by decide)),
            if_neg (hq1_ne 7 (by decide)), if_neg (hq1_ne 13 (by decide)),
            if_neg (hq1_ne 103 (by decide)), if_neg (hq1_ne 31 (by decide)),
            if_neg (hq1_ne 127 (by decide)), if_neg (hq1_ne 8191 (by decide)), if_neg hne, if_pos rfl]
        have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ q0 → c ≠ q1 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
          fun c e3 e5 e7 e13 e103 e31 e127 e8191 eq0 eq1 => by
            rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e103, if_neg e31, if_neg e127, if_neg e8191, if_neg eq0, if_neg eq1]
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
          by_cases e8191 : p = 8191
          · subst e8191; rw [b8191]; norm_num
          by_cases eq0 : p = q0
          · subst eq0; rw [bq0e]; exact hbq0_B hp
          by_cases eq1 : p = q1
          · subst eq1; rw [bq1e hp]; exact hbq1_B hp
          rw [bd p e3 e5 e7 e13 e103 e31 e127 e8191 eq0 eq1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
        refine master_z_q0 hz hP E hm β hB ?_ ?_ hZrest hKub ?_
        · intro q hq c hc hd hmin hne
          by_cases e3 : c = 3
          · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
          by_cases e5 : c = 5
          · subst e5; exact absurd hd (h5c q hq)
          by_cases e7 : c = 7
          · subst e7; obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) h7z q hq 13 h13 hd (by norm_num); rw [b7, b13]; norm_num
          by_cases e13 : c = 13
          · subst e13; obtain rfl : q = 103 := F3 13 (by norm_num) (by decide) h13z q hq 103 h103 hd (by norm_num); rw [b13, b103]; norm_num
          by_cases e103 : c = 103
          · subst e103
            have hge : 5973 ≤ q := R103_no823_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) (fun h => h823 (h ▸ hq))
            rw [b103]; exact step_ge (t := 5973) (by norm_num) hge (hB q hq).2 (by norm_num)
          by_cases e31 : c = 31
          · subst e31; exact absurd hc h31
          by_cases e127 : c = 127
          · subst e127; exact absurd hc h127
          by_cases e8191 : c = 8191
          · subst e8191
            have hge : 16381 ≤ q := R8191_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
            rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
          by_cases eq0 : c = q0
          · subst eq0; rw [bq0e]; exact hstep_q0 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq1e (h ▸ hq)) (hB q hq).2
          by_cases eq1 : c = q1
          · subst eq1; rw [bq1e hc]; exact hstep_q1 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq0e) (hB q hq).2
          exact absurd (bd c e3 e5 e7 e13 e103 e31 e127 e8191 eq0 eq1) hne
        · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127], by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
        · rw [b3, b7, b31, b127, b8191, bq0e]
          have hcmp : ((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972)))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) ≤
              ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) := by norm_num
          have hle : (4194305 / 4194304 : ℚ) * (K_ub * (((8 / 5 * (8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972)))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) * (bq0 * Z_rest))) ≤
              (4194305 / 4194304 : ℚ) * (R * (bq0 * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) := by
            rw [hR]
            have h1' := mul_le_mul_of_nonneg_left hcmp (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 4194305 / 4194304) (mul_nonneg hK0 hZ0)) hbq0_0)
            calc _ = ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (104 / 103 * (5974 / 5972)))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := by ring
              _ ≤ ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := h1'
              _ = _ := by ring
          exact lt_of_le_of_lt hle hfin
    · -- Branch B: 13 ∈ P; 31, 103 ∉ P
      obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
          if x = 3 then 8 / 5
          else if x = 5 then 6 / 5
          else if x = 7 then 8 / 7 * (14 / 13 * (1664 / 1662))
          else if x = 13 then 14 / 13 * (1664 / 1662)
          else if x = 31 then 1
          else if x = 127 then 128 / 127 * (7366 / 7364)
          else if x = 8191 then 8192 / 8191 * (16382 / 16380)
          else if x = q0 then bq0
          else if x = q1 then bq1
          else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
      have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
      have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
      have b7 : β 7 = 8 / 7 * (14 / 13 * (1664 / 1662)) := by rw [hβ]; norm_num
      have b13 : β 13 = 14 / 13 * (1664 / 1662) := by rw [hβ]; norm_num
      have b31 : β 31 = 1 := by rw [hβ]; norm_num
      have b127 : β 127 = 128 / 127 * (7366 / 7364) := by rw [hβ]; norm_num
      have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
      have bq0e : β q0 = bq0 := by
        rw [hβ, if_neg (hq0_ne 3 (by decide)), if_neg (hq0_ne 5 (by decide)),
          if_neg (hq0_ne 7 (by decide)), if_neg (hq0_ne 13 (by decide)),
          if_neg (hq0_ne 31 (by decide)), if_neg (hq0_ne 127 (by decide)),
          if_neg (hq0_ne 8191 (by decide)), if_pos rfl]
      have bq1e : q1 ∈ P → β q1 = bq1 := fun hq1P => by
        have hne : q1 ≠ q0 := fun heq => by
          rcases hq01 with h2 | hne'
          · exact (hP 2 (h2 ▸ heq ▸ hq1P)).2 rfl
          · exact hne' heq.symm
        rw [hβ, if_neg (hq1_ne 3 (by decide)), if_neg (hq1_ne 5 (by decide)),
          if_neg (hq1_ne 7 (by decide)), if_neg (hq1_ne 13 (by decide)),
          if_neg (hq1_ne 31 (by decide)), if_neg (hq1_ne 127 (by decide)),
          if_neg (hq1_ne 8191 (by decide)), if_neg hne, if_pos rfl]
      have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 127 → c ≠ 8191 → c ≠ q0 → c ≠ q1 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
        fun c e3 e5 e7 e13 e31 e127 e8191 eq0 eq1 => by
          rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e13, if_neg e31, if_neg e127, if_neg e8191, if_neg eq0, if_neg eq1]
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
        by_cases e8191 : p = 8191
        · subst e8191; rw [b8191]; norm_num
        by_cases eq0 : p = q0
        · subst eq0; rw [bq0e]; exact hbq0_B hp
        by_cases eq1 : p = q1
        · subst eq1; rw [bq1e hp]; exact hbq1_B hp
        rw [bd p e3 e5 e7 e13 e31 e127 e8191 eq0 eq1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
      refine master_z_q0 hz hP E hm β hB ?_ ?_ hZrest hKub ?_
      · intro q hq c hc hd hmin hne
        by_cases e3 : c = 3
        · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
        by_cases e5 : c = 5
        · subst e5; exact absurd hd (h5c q hq)
        by_cases e7 : c = 7
        · subst e7; obtain rfl : q = 13 := F3 7 (by norm_num) (by decide) h7z q hq 13 h13 hd (by norm_num); rw [b7, b13]; norm_num
        by_cases e13 : c = 13
        · subst e13
          have h43z : (43 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
          have hge : 1663 ≤ q := R13_no103 (hP q hq).1 hd
            (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
            (h5c q hq)
            (fun h => by have := hmin 7 (by norm_num) (by decide) h7z h; omega)
            (fun h => by have := hmin 11 (by norm_num) (by decide) h11z h; omega)
            (fun h => h17 (F1 17 (by norm_num) (by decide) h17z q hq h))
            (fun h => h43 (F1 43 (by norm_num) (by decide) h43z q hq h))
            (F6 13 (by norm_num) (by decide) h13z q hq)
            (fun h => h103 (h ▸ hq))
          rw [b13]; exact step_ge (t := 1663) (by norm_num) hge (hB q hq).2 (by norm_num)
        by_cases e31 : c = 31
        · subst e31; exact absurd hc h31
        by_cases e127 : c = 127
        · subst e127
          have hge : 7365 ≤ q := R127_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
          rw [b127]; exact step_ge (t := 7365) (by norm_num) hge (hB q hq).2 (by norm_num)
        by_cases e8191 : c = 8191
        · subst e8191
          have hge : 16381 ≤ q := R8191_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
          rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
        by_cases eq0 : c = q0
        · subst eq0; rw [bq0e]; exact hstep_q0 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq1e (h ▸ hq)) (hB q hq).2
        by_cases eq1 : c = q1
        · subst eq1; rw [bq1e hc]; exact hstep_q1 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq0e) (hB q hq).2
        exact absurd (bd c e3 e5 e7 e13 e31 e127 e8191 eq0 eq1) hne
      · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31], by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
      · rw [b3, b7, b31, b127, b8191, bq0e]
        have hcmp : ((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) ≤
            ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) := by norm_num
        have hle : (4194305 / 4194304 : ℚ) * (K_ub * (((8 / 5 * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) * (bq0 * Z_rest))) ≤
            (4194305 / 4194304 : ℚ) * (R * (bq0 * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) := by
          rw [hR]
          have h1' := mul_le_mul_of_nonneg_left hcmp (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 4194305 / 4194304) (mul_nonneg hK0 hZ0)) hbq0_0)
          calc _ = ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5 : ℚ) * (8 / 7 * (14 / 13 * (1664 / 1662))) * 1 * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := by ring
            _ ≤ ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := h1'
            _ = _ := by ring
        exact lt_of_le_of_lt hle hfin
  · -- Branch A: 13 ∉ P
    obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
        if x = 3 then 8 / 5
        else if x = 5 then 6 / 5
        else if x = 7 then 8 / 7 * (224 / 222)
        else if x = 31 then 32 / 31 * (62 / 61 * (488 / 486))
        else if x = 61 then 62 / 61 * (488 / 486)
        else if x = 127 then 128 / 127 * (7366 / 7364)
        else if x = 8191 then 8192 / 8191 * (16382 / 16380)
        else if x = q0 then bq0
        else if x = q1 then bq1
        else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
    have b3 : β 3 = 8 / 5 := by rw [hβ]; norm_num
    have b5 : β 5 = 6 / 5 := by rw [hβ]; norm_num
    have b7 : β 7 = 8 / 7 * (224 / 222) := by rw [hβ]; norm_num
    have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
    have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
    have b127 : β 127 = 128 / 127 * (7366 / 7364) := by rw [hβ]; norm_num
    have b8191 : β 8191 = 8192 / 8191 * (16382 / 16380) := by rw [hβ]; norm_num
    have bq0e : β q0 = bq0 := by
      rw [hβ, if_neg (hq0_ne 3 (by decide)), if_neg (hq0_ne 5 (by decide)),
        if_neg (hq0_ne 7 (by decide)), if_neg (hq0_ne 31 (by decide)),
        if_neg (hq0_ne 61 (by decide)), if_neg (hq0_ne 127 (by decide)),
        if_neg (hq0_ne 8191 (by decide)), if_pos rfl]
    have bq1e : q1 ∈ P → β q1 = bq1 := fun hq1P => by
      have hne : q1 ≠ q0 := fun heq => by
        rcases hq01 with h2 | hne'
        · exact (hP 2 (h2 ▸ heq ▸ hq1P)).2 rfl
        · exact hne' heq.symm
      rw [hβ, if_neg (hq1_ne 3 (by decide)), if_neg (hq1_ne 5 (by decide)),
        if_neg (hq1_ne 7 (by decide)), if_neg (hq1_ne 31 (by decide)),
        if_neg (hq1_ne 61 (by decide)), if_neg (hq1_ne 127 (by decide)),
        if_neg (hq1_ne 8191 (by decide)), if_neg hne, if_pos rfl]
    have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 31 → c ≠ 61 → c ≠ 127 → c ≠ 8191 → c ≠ q0 → c ≠ q1 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
      fun c e3 e5 e7 e31 e61 e127 e8191 eq0 eq1 => by
        rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e61, if_neg e127, if_neg e8191, if_neg eq0, if_neg eq1]
    have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3
      · subst e3; rw [b3]; norm_num
      by_cases e5 : p = 5
      · subst e5; rw [b5]; norm_num
      by_cases e7 : p = 7
      · subst e7; rw [b7]; norm_num
      by_cases e31 : p = 31
      · subst e31; rw [b31]; norm_num
      by_cases e61 : p = 61
      · subst e61; rw [b61]; norm_num
      by_cases e127 : p = 127
      · subst e127; rw [b127]; norm_num
      by_cases e8191 : p = 8191
      · subst e8191; rw [b8191]; norm_num
      by_cases eq0 : p = q0
      · subst eq0; rw [bq0e]; exact hbq0_B hp
      by_cases eq1 : p = q1
      · subst eq1; rw [bq1e hp]; exact hbq1_B hp
      rw [bd p e3 e5 e7 e31 e61 e127 e8191 eq0 eq1]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
    refine master_z_q0 hz hP E hm β hB ?_ ?_ hZrest hKub ?_
    · intro q hq c hc hd hmin hne
      by_cases e3 : c = 3
      · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
      by_cases e5 : c = 5
      · subst e5; exact absurd hd (h5c q hq)
      by_cases e7 : c = 7
      · subst e7
        have hge : 223 ≤ q := R7_no13 (hP q hq).1 hd
          (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
          (h5c q hq)
          (fun h => h13 (F1 13 (by norm_num) (by decide) h13z q hq h))
          (F6 7 (by norm_num) (by decide) h7z q hq)
          (fun h => h13 (h ▸ hq))
        rw [b7]; exact step_ge (t := 223) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases e31 : c = 31
      · subst e31
        by_cases h61 : 61 ∈ P
        · obtain rfl : q = 61 := F3 31 (by norm_num) (by decide) h31z q hq 61 h61 hd (by norm_num)
          rw [b31, b61]; norm_num
        · have hge : 991 ≤ q := R31_no61 (hP q hq).1 hd
            (fun h => by rw [T3 q hq h] at hd; norm_num at hd)
            (h5c q hq)
            (fun h => by have := hmin 7 (by norm_num) (by decide) h7z h; omega)
            (fun h => by have := hmin 13 (by norm_num) (by decide) h13z h; omega)
            (fun h => h61 (h ▸ hq))
          rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases e61 : c = 61
      · subst e61
        have hge : 487 ≤ q := R61_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
        rw [b61]; exact step_ge (t := 487) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases e127 : c = 127
      · subst e127
        have hge : 7365 ≤ q := R127_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
        rw [b127]; exact step_ge (t := 7365) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases e8191 : c = 8191
      · subst e8191
        have hge : 16381 ≤ q := R8191_z hz29 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
        rw [b8191]; exact step_ge (t := 16381) (by norm_num) hge (hB q hq).2 (by norm_num)
      by_cases eq0 : c = q0
      · subst eq0; rw [bq0e]; exact hstep_q0 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq1e (h ▸ hq)) (hB q hq).2
      by_cases eq1 : c = q1
      · subst eq1; rw [bq1e hc]; exact hstep_q1 q hq hc (β q) hd hmin (fun h => by rw [h]; exact bq0e) (hB q hq).2
      exact absurd (bd c e3 e5 e7 e31 e61 e127 e8191 eq0 eq1) hne
    · refine ⟨by rw [b3]; norm_num, by rw [b7]; norm_num, by rw [b31]; norm_num, by rw [b127]; norm_num, by rw [b8191]; norm_num, by rw [bq0e]; exact hbq0_1⟩
    · rw [b3, b7, b31, b127, b8191, bq0e]
      have hcmp : ((8 / 5 : ℚ) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) ≤
          ((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767) := by norm_num
      have hle : (4194305 / 4194304 : ℚ) * (K_ub * (((8 / 5 * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) * (bq0 * Z_rest))) ≤
          (4194305 / 4194304 : ℚ) * (R * (bq0 * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)))) := by
        rw [hR]
        have h1' := mul_le_mul_of_nonneg_left hcmp (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 4194305 / 4194304) (mul_nonneg hK0 hZ0)) hbq0_0)
        calc _ = ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5 : ℚ) * (8 / 7 * (224 / 222)) * (32 / 31 * (62 / 61 * (488 / 486))) * (128 / 127 * (7366 / 7364)) * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := by ring
          _ ≤ ((4194305 / 4194304 : ℚ) * (K_ub * Z_rest) * bq0) * (((8 / 5) * (8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (47734 / 47732))))) * 1 * 1 * (8192 / 8191 * (16382 / 16380))) * (32768 / 32767)) := h1'
          _ = _ := by ring
      exact lt_of_le_of_lt hle hfin

private theorem zleaf_29 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 29) :
    ∏ x ∈ (L.filter (fun x => 29 ∣ x + 1)).filter (fun x => x ≠ 463),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (24389 / 24386 : ℚ) * ((3364 / 3362) * (14848 / 14846)) := by
  have hz : Nat.Prime 29 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 29 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 29 ∣ x + 1)).filter (fun x => x ≠ 463)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 29 ∣ x + 1 ∧ x ≠ 463 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 29 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 29) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (29 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 29 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      24389 / 24386 := by
    have h := zleaf_bound (z := 29) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 29 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (29 ^ 3 : ℕ) = 29 ^ 2 * 29 by ring] at h3
          exact hzpow k ((by norm_num : (29 : ℕ) ∣ 29 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (29 ^ 3 : ℕ) = 29 * 29 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 29 ^ 3 ∣ x + 1)).filter (fun x => 29 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 3364 / 3362 := by
    have h := fiber_bound (u := 2 ^ 2 * 29 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 29 ^ 3 ∣ x + 1)).filter (fun x => 29 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 29 hj3) _
        rw [hj2] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hxeq : x = 2 ^ k * 29 ^ 2 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 29 ^ 3 ∣ x + 1)).filter (fun x => ¬ 29 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 14848 / 14846 := by
    have h := fiber_bound (u := 2 ^ 9 * 29) (by norm_num)
      ((S.filter (fun x => ¬ 29 ^ 3 ∣ x + 1)).filter (fun x => ¬ 29 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 29 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 10 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 29 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 9, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 29 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 29 ^ 3 ∣ x + 1))
    (fun x => 29 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_29 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 29 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 29 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 29 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 29) (q0 := 463) (q1 := 2) (bq0 := 464 / 463 * (26854 / 26852)) (bq1 := 1)
    (R := (842 / 841 : ℚ) * ((24389 / 24386) * ((3364 / 3362) * (14848 / 14846))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 26853 ≤ q := R463_z (z := 29) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 26853) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_29 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 29) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_47 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 47) :
    ∏ x ∈ (L.filter (fun x => 47 ∣ x + 1)).filter (fun x => x ≠ 751),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (103823 / 103820 : ℚ) * ((2209 / 2207) * (1504 / 1502)) := by
  have hz : Nat.Prime 47 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 47 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 47 ∣ x + 1)).filter (fun x => x ≠ 751)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 47 ∣ x + 1 ∧ x ≠ 751 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 47 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 47) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (47 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 47 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      103823 / 103820 := by
    have h := zleaf_bound (z := 47) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 47 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (47 ^ 3 : ℕ) = 47 ^ 2 * 47 by ring] at h3
          exact hzpow k ((by norm_num : (47 : ℕ) ∣ 47 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (47 ^ 3 : ℕ) = 47 * 47 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 47 ^ 3 ∣ x + 1)).filter (fun x => 47 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 2209 / 2207 := by
    have h := fiber_bound (u := 47 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 47 ^ 3 ∣ x + 1)).filter (fun x => 47 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 47 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 47 ^ 3 ∣ x + 1)).filter (fun x => ¬ 47 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1504 / 1502 := by
    have h := fiber_bound (u := 2 ^ 5 * 47) (by norm_num)
      ((S.filter (fun x => ¬ 47 ^ 3 ∣ x + 1)).filter (fun x => ¬ 47 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 47 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 6 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 47 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 5, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 47 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 47 ^ 3 ∣ x + 1))
    (fun x => 47 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_47 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 47 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 47 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 47 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 47) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 47) (q0 := 751) (q1 := 2) (bq0 := 752 / 751 * (6008 / 6006)) (bq1 := 1)
    (R := (4879682 / 4879681 : ℚ) * ((103823 / 103820) * ((2209 / 2207) * (1504 / 1502))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 6007 ≤ q := R751_z (z := 47) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 6007) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_47 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 47) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_59 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 59) :
    ∏ x ∈ (L.filter (fun x => 59 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (205379 / 205376 : ℚ) * ((3481 / 3479) * (944 / 942)) := by
  have hz : Nat.Prime 59 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 59 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 59 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 59 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 59 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 59) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (59 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 59 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      205379 / 205376 := by
    have h := zleaf_bound (z := 59) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 59 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (59 ^ 3 : ℕ) = 59 ^ 2 * 59 by ring] at h3
          exact hzpow k ((by norm_num : (59 : ℕ) ∣ 59 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (59 ^ 3 : ℕ) = 59 * 59 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 59 ^ 3 ∣ x + 1)).filter (fun x => 59 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 3481 / 3479 := by
    have h := fiber_bound (u := 59 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 59 ^ 3 ∣ x + 1)).filter (fun x => 59 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 59 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 59 ^ 3 ∣ x + 1)).filter (fun x => ¬ 59 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 944 / 942 := by
    have h := fiber_bound (u := 2 ^ 4 * 59) (by norm_num)
      ((S.filter (fun x => ¬ 59 ^ 3 ∣ x + 1)).filter (fun x => ¬ 59 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 59 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 5 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 59 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 4, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 59 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 59 ^ 3 ∣ x + 1))
    (fun x => 59 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_59 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 59 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 59 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 59 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 59) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (3482 / 3481 : ℚ) * ((205379 / 205376) * ((3481 / 3479) * (944 / 942))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_59 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 59) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_71 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 71) :
    ∏ x ∈ (L.filter (fun x => 71 ∣ x + 1)).filter (fun x => x ≠ 283),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (357911 / 357908 : ℚ) * ((5041 / 5039) * (18176 / 18174)) := by
  have hz : Nat.Prime 71 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 71 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 71 ∣ x + 1)).filter (fun x => x ≠ 283)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 71 ∣ x + 1 ∧ x ≠ 283 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 71 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 71) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (71 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 71 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      357911 / 357908 := by
    have h := zleaf_bound (z := 71) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 71 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (71 ^ 3 : ℕ) = 71 ^ 2 * 71 by ring] at h3
          exact hzpow k ((by norm_num : (71 : ℕ) ∣ 71 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (71 ^ 3 : ℕ) = 71 * 71 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 71 ^ 3 ∣ x + 1)).filter (fun x => 71 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 5041 / 5039 := by
    have h := fiber_bound (u := 71 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 71 ^ 3 ∣ x + 1)).filter (fun x => 71 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 71 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 71 ^ 3 ∣ x + 1)).filter (fun x => ¬ 71 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 18176 / 18174 := by
    have h := fiber_bound (u := 2 ^ 8 * 71) (by norm_num)
      ((S.filter (fun x => ¬ 71 ^ 3 ∣ x + 1)).filter (fun x => ¬ 71 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 71 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 9 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 71 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 8, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 71 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 71 ^ 3 ∣ x + 1))
    (fun x => 71 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_71 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 71 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 71 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 71 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 71) (q0 := 283) (q1 := 2) (bq0 := 284 / 283 * (40186 / 40184)) (bq1 := 1)
    (R := (5042 / 5041 : ℚ) * ((357911 / 357908) * ((5041 / 5039) * (18176 / 18174))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 40185 ≤ q := R283_z (z := 71) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 40185) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_71 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 71) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_89 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 89) :
    ∏ x ∈ (L.filter (fun x => 89 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (704969 / 704966 : ℚ) * ((7921 / 7919) * (712 / 710)) := by
  have hz : Nat.Prime 89 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 89 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 89 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 89 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 89 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 89) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (89 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 89 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      704969 / 704966 := by
    have h := zleaf_bound (z := 89) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 89 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (89 ^ 3 : ℕ) = 89 ^ 2 * 89 by ring] at h3
          exact hzpow k ((by norm_num : (89 : ℕ) ∣ 89 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (89 ^ 3 : ℕ) = 89 * 89 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 89 ^ 3 ∣ x + 1)).filter (fun x => 89 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 7921 / 7919 := by
    have h := fiber_bound (u := 89 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 89 ^ 3 ∣ x + 1)).filter (fun x => 89 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 89 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 89 ^ 3 ∣ x + 1)).filter (fun x => ¬ 89 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 712 / 710 := by
    have h := fiber_bound (u := 2 ^ 3 * 89) (by norm_num)
      ((S.filter (fun x => ¬ 89 ^ 3 ∣ x + 1)).filter (fun x => ¬ 89 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 89 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 89 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 89 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 89 ^ 3 ∣ x + 1))
    (fun x => 89 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_89 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 89 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 89 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 89 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 89) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (7922 / 7921 : ℚ) * ((704969 / 704966) * ((7921 / 7919) * (712 / 710))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_89 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 89) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_101 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 101) :
    ∏ x ∈ (L.filter (fun x => 101 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (1030301 / 1030298 : ℚ) * ((10201 / 10199) * (808 / 806)) := by
  have hz : Nat.Prime 101 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 101 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 101 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 101 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 101 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 101) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (101 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 101 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      1030301 / 1030298 := by
    have h := zleaf_bound (z := 101) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 101 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (101 ^ 3 : ℕ) = 101 ^ 2 * 101 by ring] at h3
          exact hzpow k ((by norm_num : (101 : ℕ) ∣ 101 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (101 ^ 3 : ℕ) = 101 * 101 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 101 ^ 3 ∣ x + 1)).filter (fun x => 101 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 10201 / 10199 := by
    have h := fiber_bound (u := 101 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 101 ^ 3 ∣ x + 1)).filter (fun x => 101 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 101 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 101 ^ 3 ∣ x + 1)).filter (fun x => ¬ 101 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 808 / 806 := by
    have h := fiber_bound (u := 2 ^ 3 * 101) (by norm_num)
      ((S.filter (fun x => ¬ 101 ^ 3 ∣ x + 1)).filter (fun x => ¬ 101 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 101 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 101 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 101 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 101 ^ 3 ∣ x + 1))
    (fun x => 101 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_101 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 101 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 101 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 101 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 101) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (10202 / 10201 : ℚ) * ((1030301 / 1030298) * ((10201 / 10199) * (808 / 806))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_101 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 101) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_107 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 107) :
    ∏ x ∈ (L.filter (fun x => 107 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (1225043 / 1225040 : ℚ) * ((11449 / 11447) * (856 / 854)) := by
  have hz : Nat.Prime 107 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 107 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 107 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 107 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 107 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 107) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (107 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 107 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      1225043 / 1225040 := by
    have h := zleaf_bound (z := 107) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 107 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (107 ^ 3 : ℕ) = 107 ^ 2 * 107 by ring] at h3
          exact hzpow k ((by norm_num : (107 : ℕ) ∣ 107 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (107 ^ 3 : ℕ) = 107 * 107 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 107 ^ 3 ∣ x + 1)).filter (fun x => 107 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 11449 / 11447 := by
    have h := fiber_bound (u := 107 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 107 ^ 3 ∣ x + 1)).filter (fun x => 107 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 107 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 107 ^ 3 ∣ x + 1)).filter (fun x => ¬ 107 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 856 / 854 := by
    have h := fiber_bound (u := 2 ^ 3 * 107) (by norm_num)
      ((S.filter (fun x => ¬ 107 ^ 3 ∣ x + 1)).filter (fun x => ¬ 107 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 107 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 107 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 107 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 107 ^ 3 ∣ x + 1))
    (fun x => 107 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_107 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 107 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 107 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 107 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 107) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 107) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (131079602 / 131079601 : ℚ) * ((1225043 / 1225040) * ((11449 / 11447) * (856 / 854))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_107 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 107) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_113 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 113) :
    ∏ x ∈ (L.filter (fun x => 113 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (1442897 / 1442894 : ℚ) * ((12769 / 12767) * (904 / 902)) := by
  have hz : Nat.Prime 113 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 113 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 113 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 113 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 113 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 113) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (113 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 113 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      1442897 / 1442894 := by
    have h := zleaf_bound (z := 113) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 113 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (113 ^ 3 : ℕ) = 113 ^ 2 * 113 by ring] at h3
          exact hzpow k ((by norm_num : (113 : ℕ) ∣ 113 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (113 ^ 3 : ℕ) = 113 * 113 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 113 ^ 3 ∣ x + 1)).filter (fun x => 113 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 12769 / 12767 := by
    have h := fiber_bound (u := 113 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 113 ^ 3 ∣ x + 1)).filter (fun x => 113 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 113 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 113 ^ 3 ∣ x + 1)).filter (fun x => ¬ 113 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 904 / 902 := by
    have h := fiber_bound (u := 2 ^ 3 * 113) (by norm_num)
      ((S.filter (fun x => ¬ 113 ^ 3 ∣ x + 1)).filter (fun x => ¬ 113 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 113 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 113 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 113 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 113 ^ 3 ∣ x + 1))
    (fun x => 113 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_113 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 113 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 113 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 113 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 113) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 113) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (163047362 / 163047361 : ℚ) * ((1442897 / 1442894) * ((12769 / 12767) * (904 / 902))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_113 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 113) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_131 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 131) :
    ∏ x ∈ (L.filter (fun x => 131 ∣ x + 1)).filter (fun x => x ≠ 523),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (2248091 / 2248088 : ℚ) * ((17161 / 17159) * (1048 / 1046)) := by
  have hz : Nat.Prime 131 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 131 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 131 ∣ x + 1)).filter (fun x => x ≠ 523)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 131 ∣ x + 1 ∧ x ≠ 523 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 131 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 131) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (131 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 131 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      2248091 / 2248088 := by
    have h := zleaf_bound (z := 131) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 131 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (131 ^ 3 : ℕ) = 131 ^ 2 * 131 by ring] at h3
          exact hzpow k ((by norm_num : (131 : ℕ) ∣ 131 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (131 ^ 3 : ℕ) = 131 * 131 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 131 ^ 3 ∣ x + 1)).filter (fun x => 131 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 17161 / 17159 := by
    have h := fiber_bound (u := 131 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 131 ^ 3 ∣ x + 1)).filter (fun x => 131 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 131 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 131 ^ 3 ∣ x + 1)).filter (fun x => ¬ 131 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1048 / 1046 := by
    have h := fiber_bound (u := 2 ^ 3 * 131) (by norm_num)
      ((S.filter (fun x => ¬ 131 ^ 3 ∣ x + 1)).filter (fun x => ¬ 131 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 131 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 131 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 131 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 131 ^ 3 ∣ x + 1))
    (fun x => 131 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_131 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 131 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 131 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 131 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 131) (q0 := 523) (q1 := 2) (bq0 := 524 / 523 * (66944 / 66942)) (bq1 := 1)
    (R := (17162 / 17161 : ℚ) * ((2248091 / 2248088) * ((17161 / 17159) * (1048 / 1046))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 66943 ≤ q := R523_z (z := 131) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 66943) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_131 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 131) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_137 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 137) :
    ∏ x ∈ (L.filter (fun x => 137 ∣ x + 1)).filter (fun x => x ≠ 547),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (2571353 / 2571350 : ℚ) * ((18769 / 18767) * (4384 / 4382)) := by
  have hz : Nat.Prime 137 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 137 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 137 ∣ x + 1)).filter (fun x => x ≠ 547)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 137 ∣ x + 1 ∧ x ≠ 547 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 137 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 137) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (137 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 137 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      2571353 / 2571350 := by
    have h := zleaf_bound (z := 137) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 137 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (137 ^ 3 : ℕ) = 137 ^ 2 * 137 by ring] at h3
          exact hzpow k ((by norm_num : (137 : ℕ) ∣ 137 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (137 ^ 3 : ℕ) = 137 * 137 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 137 ^ 3 ∣ x + 1)).filter (fun x => 137 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 18769 / 18767 := by
    have h := fiber_bound (u := 137 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 137 ^ 3 ∣ x + 1)).filter (fun x => 137 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 137 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 137 ^ 3 ∣ x + 1)).filter (fun x => ¬ 137 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 4384 / 4382 := by
    have h := fiber_bound (u := 2 ^ 5 * 137) (by norm_num)
      ((S.filter (fun x => ¬ 137 ^ 3 ∣ x + 1)).filter (fun x => ¬ 137 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 137 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 6 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 137 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 5, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 137 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 137 ^ 3 ∣ x + 1))
    (fun x => 137 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_137 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 137 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 137 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 137 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 137) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 137) (q0 := 547) (q1 := 2) (bq0 := 548 / 547 * (1094 / 1092)) (bq1 := 1)
    (R := (352275362 / 352275361 : ℚ) * ((2571353 / 2571350) * ((18769 / 18767) * (4384 / 4382))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 1093 ≤ q := R547_z (z := 137) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 1093) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_137 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 137) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_149 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 149) :
    ∏ x ∈ (L.filter (fun x => 149 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (3307949 / 3307946 : ℚ) * ((22201 / 22199) * (596 / 594)) := by
  have hz : Nat.Prime 149 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 149 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 149 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 149 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 149 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 149) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (149 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 149 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      3307949 / 3307946 := by
    have h := zleaf_bound (z := 149) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 149 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (149 ^ 3 : ℕ) = 149 ^ 2 * 149 by ring] at h3
          exact hzpow k ((by norm_num : (149 : ℕ) ∣ 149 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (149 ^ 3 : ℕ) = 149 * 149 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 149 ^ 3 ∣ x + 1)).filter (fun x => 149 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 22201 / 22199 := by
    have h := fiber_bound (u := 149 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 149 ^ 3 ∣ x + 1)).filter (fun x => 149 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 149 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 149 ^ 3 ∣ x + 1)).filter (fun x => ¬ 149 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 596 / 594 := by
    have h := fiber_bound (u := 2 ^ 2 * 149) (by norm_num)
      ((S.filter (fun x => ¬ 149 ^ 3 ∣ x + 1)).filter (fun x => ¬ 149 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 149 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 149 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 149 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 149 ^ 3 ∣ x + 1))
    (fun x => 149 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_149 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 149 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 149 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 149 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 149) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (22202 / 22201 : ℚ) * ((3307949 / 3307946) * ((22201 / 22199) * (596 / 594))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_149 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 149) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_167 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 167) :
    ∏ x ∈ (L.filter (fun x => 167 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (4657463 / 4657460 : ℚ) * ((27889 / 27887) * (668 / 666)) := by
  have hz : Nat.Prime 167 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 167 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 167 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 167 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 167 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 167) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (167 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 167 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      4657463 / 4657460 := by
    have h := zleaf_bound (z := 167) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 167 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (167 ^ 3 : ℕ) = 167 ^ 2 * 167 by ring] at h3
          exact hzpow k ((by norm_num : (167 : ℕ) ∣ 167 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (167 ^ 3 : ℕ) = 167 * 167 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 167 ^ 3 ∣ x + 1)).filter (fun x => 167 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 27889 / 27887 := by
    have h := fiber_bound (u := 167 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 167 ^ 3 ∣ x + 1)).filter (fun x => 167 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 167 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 167 ^ 3 ∣ x + 1)).filter (fun x => ¬ 167 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 668 / 666 := by
    have h := fiber_bound (u := 2 ^ 2 * 167) (by norm_num)
      ((S.filter (fun x => ¬ 167 ^ 3 ∣ x + 1)).filter (fun x => ¬ 167 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 167 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 167 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 167 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 167 ^ 3 ∣ x + 1))
    (fun x => 167 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_167 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 167 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 167 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 167 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 167) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 167) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (777796322 / 777796321 : ℚ) * ((4657463 / 4657460) * ((27889 / 27887) * (668 / 666))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_167 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 167) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_173 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 173) :
    ∏ x ∈ (L.filter (fun x => 173 ∣ x + 1)).filter (fun x => x ≠ 691),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (5177717 / 5177714 : ℚ) * ((29929 / 29927) * (1384 / 1382)) := by
  have hz : Nat.Prime 173 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 173 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 173 ∣ x + 1)).filter (fun x => x ≠ 691)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 173 ∣ x + 1 ∧ x ≠ 691 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 173 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 173) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (173 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 173 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      5177717 / 5177714 := by
    have h := zleaf_bound (z := 173) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 173 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (173 ^ 3 : ℕ) = 173 ^ 2 * 173 by ring] at h3
          exact hzpow k ((by norm_num : (173 : ℕ) ∣ 173 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (173 ^ 3 : ℕ) = 173 * 173 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 173 ^ 3 ∣ x + 1)).filter (fun x => 173 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 29929 / 29927 := by
    have h := fiber_bound (u := 173 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 173 ^ 3 ∣ x + 1)).filter (fun x => 173 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 173 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 173 ^ 3 ∣ x + 1)).filter (fun x => ¬ 173 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 1384 / 1382 := by
    have h := fiber_bound (u := 2 ^ 3 * 173) (by norm_num)
      ((S.filter (fun x => ¬ 173 ^ 3 ∣ x + 1)).filter (fun x => ¬ 173 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 173 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 173 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hneq0; norm_num at hneq0
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 173 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 173 ^ 3 ∣ x + 1))
    (fun x => 173 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_173 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 173 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 173 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 173 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 173) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 173) (q0 := 691) (q1 := 1381) (bq0 := 692 / 691 * (1382 / 1381 * (11048 / 11046))) (bq1 := 1382 / 1381 * (11048 / 11046))
    (R := (895745042 / 895745041 : ℚ) * ((5177717 / 5177714) * ((29929 / 29927) * (1384 / 1382))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin hwq hwqB => by
      by_cases hq1 : q = 1381
      · rw [hwq hq1]; norm_num
      · have hge : 5527 ≤ q := R691_no1381_z (z := 173) (le_refl _) (hP q hq).1 hd
          (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3) hq1
        exact step_ge (t := 5527) (by norm_num) hge hwqB (by norm_num))
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 11047 ≤ q := R1381_z (z := 173) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 11047) (by norm_num) hge hwqB (by norm_num))
    (fun L hLP hleaf => zleaf_173 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 173) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_179 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 179) :
    ∏ x ∈ (L.filter (fun x => 179 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (5735339 / 5735336 : ℚ) * ((32041 / 32039) * (716 / 714)) := by
  have hz : Nat.Prime 179 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 179 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 179 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 179 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 179 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 179) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (179 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 179 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      5735339 / 5735336 := by
    have h := zleaf_bound (z := 179) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 179 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (179 ^ 3 : ℕ) = 179 ^ 2 * 179 by ring] at h3
          exact hzpow k ((by norm_num : (179 : ℕ) ∣ 179 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (179 ^ 3 : ℕ) = 179 * 179 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 179 ^ 3 ∣ x + 1)).filter (fun x => 179 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 32041 / 32039 := by
    have h := fiber_bound (u := 179 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 179 ^ 3 ∣ x + 1)).filter (fun x => 179 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 179 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 179 ^ 3 ∣ x + 1)).filter (fun x => ¬ 179 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 716 / 714 := by
    have h := fiber_bound (u := 2 ^ 2 * 179) (by norm_num)
      ((S.filter (fun x => ¬ 179 ^ 3 ∣ x + 1)).filter (fun x => ¬ 179 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 179 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 179 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 179 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 179 ^ 3 ∣ x + 1))
    (fun x => 179 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_179 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 179 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 179 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 179 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 179) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (32042 / 32041 : ℚ) * ((5735339 / 5735336) * ((32041 / 32039) * (716 / 714))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_179 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 179) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_191 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 191) :
    ∏ x ∈ (L.filter (fun x => 191 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (6967871 / 6967868 : ℚ) * ((36481 / 36479) * (764 / 762)) := by
  have hz : Nat.Prime 191 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 191 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 191 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 191 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 191 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 191) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (191 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 191 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      6967871 / 6967868 := by
    have h := zleaf_bound (z := 191) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 191 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (191 ^ 3 : ℕ) = 191 ^ 2 * 191 by ring] at h3
          exact hzpow k ((by norm_num : (191 : ℕ) ∣ 191 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (191 ^ 3 : ℕ) = 191 * 191 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 191 ^ 3 ∣ x + 1)).filter (fun x => 191 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 36481 / 36479 := by
    have h := fiber_bound (u := 191 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 191 ^ 3 ∣ x + 1)).filter (fun x => 191 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 191 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 191 ^ 3 ∣ x + 1)).filter (fun x => ¬ 191 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 764 / 762 := by
    have h := fiber_bound (u := 2 ^ 2 * 191) (by norm_num)
      ((S.filter (fun x => ¬ 191 ^ 3 ∣ x + 1)).filter (fun x => ¬ 191 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 191 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 191 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 191 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 191 ^ 3 ∣ x + 1))
    (fun x => 191 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 191 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 191 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 191 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 191) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (36482 / 36481 : ℚ) * ((6967871 / 6967868) * ((36481 / 36479) * (764 / 762))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_191 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 191) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_197 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 197) :
    ∏ x ∈ (L.filter (fun x => 197 ∣ x + 1)).filter (fun x => x ≠ 787),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (7645373 / 7645370 : ℚ) * ((38809 / 38807) * (788 / 786)) := by
  have hz : Nat.Prime 197 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 197 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 197 ∣ x + 1)).filter (fun x => x ≠ 787)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 197 ∣ x + 1 ∧ x ≠ 787 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 197 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 197) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (197 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 197 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      7645373 / 7645370 := by
    have h := zleaf_bound (z := 197) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 197 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (197 ^ 3 : ℕ) = 197 ^ 2 * 197 by ring] at h3
          exact hzpow k ((by norm_num : (197 : ℕ) ∣ 197 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (197 ^ 3 : ℕ) = 197 * 197 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 197 ^ 3 ∣ x + 1)).filter (fun x => 197 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 38809 / 38807 := by
    have h := fiber_bound (u := 197 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 197 ^ 3 ∣ x + 1)).filter (fun x => 197 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 197 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 197 ^ 3 ∣ x + 1)).filter (fun x => ¬ 197 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 788 / 786 := by
    have h := fiber_bound (u := 2 ^ 2 * 197) (by norm_num)
      ((S.filter (fun x => ¬ 197 ^ 3 ∣ x + 1)).filter (fun x => ¬ 197 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 197 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 197 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hneq0; norm_num at hneq0
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 197 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 197 ^ 3 ∣ x + 1))
    (fun x => 197 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_197 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 197 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 197 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 197 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 197) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 197) (q0 := 787) (q1 := 2) (bq0 := 788 / 787 * (25184 / 25182)) (bq1 := 1)
    (R := (1506138482 / 1506138481 : ℚ) * ((7645373 / 7645370) * ((38809 / 38807) * (788 / 786))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 25183 ≤ q := R787_z (z := 197) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 25183) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_197 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 197) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_227 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 227) :
    ∏ x ∈ (L.filter (fun x => 227 ∣ x + 1)).filter (fun x => x ≠ 907),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (11697083 / 11697080 : ℚ) * ((51529 / 51527) * (908 / 906)) := by
  have hz : Nat.Prime 227 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 227 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 227 ∣ x + 1)).filter (fun x => x ≠ 907)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 227 ∣ x + 1 ∧ x ≠ 907 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 227 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 227) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (227 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 227 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      11697083 / 11697080 := by
    have h := zleaf_bound (z := 227) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 227 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (227 ^ 3 : ℕ) = 227 ^ 2 * 227 by ring] at h3
          exact hzpow k ((by norm_num : (227 : ℕ) ∣ 227 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (227 ^ 3 : ℕ) = 227 * 227 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 227 ^ 3 ∣ x + 1)).filter (fun x => 227 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 51529 / 51527 := by
    have h := fiber_bound (u := 227 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 227 ^ 3 ∣ x + 1)).filter (fun x => 227 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 227 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 227 ^ 3 ∣ x + 1)).filter (fun x => ¬ 227 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 908 / 906 := by
    have h := fiber_bound (u := 2 ^ 2 * 227) (by norm_num)
      ((S.filter (fun x => ¬ 227 ^ 3 ∣ x + 1)).filter (fun x => ¬ 227 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 227 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 227 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hneq0; norm_num at hneq0
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 227 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 227 ^ 3 ∣ x + 1))
    (fun x => 227 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_227 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 227 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 227 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 227 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 227) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 227) (q0 := 907) (q1 := 2) (bq0 := 908 / 907 * (29024 / 29022)) (bq1 := 1)
    (R := (2655237842 / 2655237841 : ℚ) * ((11697083 / 11697080) * ((51529 / 51527) * (908 / 906))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun _ => by norm_num) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun q hq _ wq hd hmin _ hwqB => by
      have hge : 29023 ≤ q := R907_z (z := 227) (le_refl _) (hP q hq).1 hd
        (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      exact step_ge (t := 29023) (by norm_num) hge hwqB (by norm_num))
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_227 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 227) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_233 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 233) :
    ∏ x ∈ (L.filter (fun x => 233 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (12649337 / 12649334 : ℚ) * ((54289 / 54287) * (932 / 930)) := by
  have hz : Nat.Prime 233 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 233 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 233 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 233 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 233 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 233) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (233 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 233 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      12649337 / 12649334 := by
    have h := zleaf_bound (z := 233) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 233 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (233 ^ 3 : ℕ) = 233 ^ 2 * 233 by ring] at h3
          exact hzpow k ((by norm_num : (233 : ℕ) ∣ 233 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (233 ^ 3 : ℕ) = 233 * 233 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 233 ^ 3 ∣ x + 1)).filter (fun x => 233 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 54289 / 54287 := by
    have h := fiber_bound (u := 233 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 233 ^ 3 ∣ x + 1)).filter (fun x => 233 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 233 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 233 ^ 3 ∣ x + 1)).filter (fun x => ¬ 233 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 932 / 930 := by
    have h := fiber_bound (u := 2 ^ 2 * 233) (by norm_num)
      ((S.filter (fun x => ¬ 233 ^ 3 ∣ x + 1)).filter (fun x => ¬ 233 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 233 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 3 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 233 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 233 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 233 ^ 3 ∣ x + 1))
    (fun x => 233 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_233 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 233 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 233 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 233 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 233) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 233) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (2947295522 / 2947295521 : ℚ) * ((12649337 / 12649334) * ((54289 / 54287) * (932 / 930))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_233 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 233) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

private theorem zleaf_239 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 239) :
    ∏ x ∈ (L.filter (fun x => 239 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (13651919 / 13651916 : ℚ) * ((57121 / 57119) * (478 / 476)) := by
  have hz : Nat.Prime 239 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 239 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 239 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 239 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 239 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 239) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (239 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 239 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      13651919 / 13651916 := by
    have h := zleaf_bound (z := 239) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 239 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (239 ^ 3 : ℕ) = 239 ^ 2 * 239 by ring] at h3
          exact hzpow k ((by norm_num : (239 : ℕ) ∣ 239 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (239 ^ 3 : ℕ) = 239 * 239 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 239 ^ 3 ∣ x + 1)).filter (fun x => 239 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 57121 / 57119 := by
    have h := fiber_bound (u := 239 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 239 ^ 3 ∣ x + 1)).filter (fun x => 239 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 239 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 239 ^ 3 ∣ x + 1)).filter (fun x => ¬ 239 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 478 / 476 := by
    have h := fiber_bound (u := 2 ^ 1 * 239) (by norm_num)
      ((S.filter (fun x => ¬ 239 ^ 3 ∣ x + 1)).filter (fun x => ¬ 239 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 239 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 239 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 239 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 239 ^ 3 ∣ x + 1))
    (fun x => 239 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_239 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 239 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 239 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 239 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 239) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (57122 / 57121 : ℚ) * ((13651919 / 13651916) * ((57121 / 57119) * (478 / 476))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_239 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 239) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_251 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 251) :
    ∏ x ∈ (L.filter (fun x => 251 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (15813251 / 15813248 : ℚ) * ((63001 / 62999) * (502 / 500)) := by
  have hz : Nat.Prime 251 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 251 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 251 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 251 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 251 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 251) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (251 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 251 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      15813251 / 15813248 := by
    have h := zleaf_bound (z := 251) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 251 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (251 ^ 3 : ℕ) = 251 ^ 2 * 251 by ring] at h3
          exact hzpow k ((by norm_num : (251 : ℕ) ∣ 251 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (251 ^ 3 : ℕ) = 251 * 251 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 251 ^ 3 ∣ x + 1)).filter (fun x => 251 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 63001 / 62999 := by
    have h := fiber_bound (u := 251 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 251 ^ 3 ∣ x + 1)).filter (fun x => 251 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 251 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 251 ^ 3 ∣ x + 1)).filter (fun x => ¬ 251 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 502 / 500 := by
    have h := fiber_bound (u := 2 ^ 1 * 251) (by norm_num)
      ((S.filter (fun x => ¬ 251 ^ 3 ∣ x + 1)).filter (fun x => ¬ 251 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 251 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 251 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 251 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 251 ^ 3 ∣ x + 1))
    (fun x => 251 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_251 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 251 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 251 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 251 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by

  exact eliminate_m2_q01 (z := 251) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (63002 / 63001 : ℚ) * ((15813251 / 15813248) * ((63001 / 62999) * (502 / 500))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_251 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 251) (b := 2) (by norm_num) he2)
    (by norm_num) (by norm_num)

private theorem zleaf_257 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257) :
    ∏ x ∈ (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 2),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (16974593 / 16974590 : ℚ) * ((66049 / 66047) * (514 / 512)) := by
  have hz : Nat.Prime 257 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 257 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 257 ∣ x + 1)).filter (fun x => x ≠ 2)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 257 ∣ x + 1 ∧ x ≠ 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 257) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (257 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 257 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      16974593 / 16974590 := by
    have h := zleaf_bound (z := 257) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 257 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (257 ^ 3 : ℕ) = 257 ^ 2 * 257 by ring] at h3
          exact hzpow k ((by norm_num : (257 : ℕ) ∣ 257 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (257 ^ 3 : ℕ) = 257 * 257 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1)).filter (fun x => 257 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 66049 / 66047 := by
    have h := fiber_bound (u := 257 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1)).filter (fun x => 257 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 257 hj3) _
        rw [hj2] at hkj
        refine ⟨k, hk, ?_⟩
        exact hkj)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 514 / 512 := by
    have h := fiber_bound (u := 2 ^ 1 * 257) (by norm_num)
      ((S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1)).filter (fun x => ¬ 257 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 257 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 2 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hneq0 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 257 - 1 := by omega
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 1, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 257 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 257 ^ 3 ∣ x + 1))
    (fun x => 257 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_257 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he2 : 2 ≤ e) (hev : Even e) (hno5 : ¬ 5 ∣ 1 + 257 ^ e)
    (h3P : 3 ∈ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) :
    False := by
  have h4e : 4 ∣ e := four_dvd_of_even_not_five (z := 257) (by norm_num) hev hno5
  have he4 : 4 ≤ e := by obtain ⟨t, ht⟩ := h4e; omega
  exact eliminate_m2_q01 (z := 257) (q0 := 2) (q1 := 2) (bq0 := 1) (bq1 := 1)
    (R := (4362470402 / 4362470401 : ℚ) * ((16974593 / 16974590) * ((66049 / 66047) * (514 / 512))))
    (by norm_num) (by norm_num) (by norm_num) hP E hm h3P h5P h5c T3
    (by decide) (by decide) (by decide)
    (fun h => absurd rfl (hP 2 h).2) (fun h => absurd rfl (hP 2 h).2)
    (by norm_num) (by norm_num)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun _ _ hc _ _ _ _ _ => absurd rfl (hP 2 hc).2)
    (fun L hLP hleaf => zleaf_257 (fun x hx => hP x (hLP hx)) hleaf)
    (by simpa only [Nat.cast_ofNat] using kk_le_const (z := 257) (b := 4) (by norm_num) he4)
    (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
private theorem classify_z_mod3_2 {z : ℕ} (hz : z.Prime) (h11 : 11 ≤ z) (h257 : z ≤ 257)
    (h3 : z % 3 = 2) :
    (z = 11 ∨ z = 17) ∨ (z = 23 ∨ z = 41) ∨ (z = 53 ∨ z = 83) ∨
    z = 29 ∨ z = 47 ∨ z = 59 ∨ z = 71 ∨ z = 89 ∨ z = 101 ∨ z = 107 ∨ z = 113 ∨ z = 131 ∨ z = 137 ∨ z = 149 ∨ z = 167 ∨ z = 173 ∨ z = 179 ∨ z = 191 ∨ z = 197 ∨ z = 227 ∨ z = 233 ∨ z = 239 ∨ z = 251 ∨ z = 257 := by
  have hz2 : z ≠ 2 := by omega
  have hodd : z % 2 = 1 := by
    rcases hz.eq_two_or_odd with h | h
    · exact absurd h hz2
    · exact h
  have ht : ∃ t, z = 6 * t + 5 := ⟨z / 6, by omega⟩
  obtain ⟨t, rfl⟩ := ht
  have ht1 : 1 ≤ t := by omega
  have ht43 : t < 43 := by omega
  interval_cases t
  · omega
  · omega
  · omega
  · omega
  · norm_num at hz
  · omega
  · omega
  · omega
  · omega
  · norm_num at hz
  · omega
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · omega
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · omega
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · omega
  · norm_num at hz
  · omega
  · omega
  · norm_num at hz
  · norm_num at hz
  · norm_num at hz
  · norm_num at hz
  · omega
  · omega
  · omega
  · norm_num at hz
  · omega
  · omega

/-- Remaining Sylvester-core primes `z ∈ {11, 17}`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z ≤ 257 →
    z % 3 = 2 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    Even (n.factorization z) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) → (¬ 5 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (z = 11 ∨ z = 17) →
    padicValNat 2 n ≤ A

/-- Remaining Sylvester-core primes `z ∈ {23, 41}`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z ≤ 257 →
    z % 3 = 2 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    Even (n.factorization z) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) → (¬ 5 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (z = 23 ∨ z = 41) →
    padicValNat 2 n ≤ A

/-- Remaining Sylvester-core primes `z ∈ {53, 83}`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 11 ≤ z → z ≤ 257 →
    z % 3 = 2 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    Even (n.factorization z) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) → (¬ 5 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (z = 53 ∨ z = 83) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max 21 (max A1 (max A2 A3)), ?_⟩
  intro n hn z hz hz11 hz257 hz3 hS hev hm20 hm28 h5n hno3 hno5 hm4
  by_cases hm22 : 22 ≤ padicValNat 2 n
  · obtain ⟨hzn, hsim⟩ := simple_of_unique_repeated hn.2.ne' hS
    have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
    have hz2 : z ≠ 2 := by omega
    obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf hz2 hsim
    rw [Nat.factorization_def n Nat.prime_two] at E
    have he2 : 2 ≤ n.factorization z :=
      (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS z).mpr rfl).2.2
    obtain ⟨h3P, h5P, h5c, T3⟩ := setup5 hP hz (by omega) E hm4
    rcases classify_z_mod3_2 hz hz11 hz257 hz3 with h11_17 | h23_41 | h53_83 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hA1 n hn z hz hz11 hz257 hz3 hS hev hm20 hm28 h5n hno3 hno5 hm4 h11_17).trans
        ((le_max_left A1 _).trans (le_max_right 21 _))
    · exact (hA2 n hn z hz hz11 hz257 hz3 hS hev hm20 hm28 h5n hno3 hno5 hm4 h23_41).trans
        (((le_max_left A2 A3).trans (le_max_right A1 _)).trans (le_max_right 21 _))
    · exact (hA3 n hn z hz hz11 hz257 hz3 hS hev hm20 hm28 h5n hno3 hno5 hm4 h53_83).trans
        (((le_max_right A2 A3).trans (le_max_right A1 _)).trans (le_max_right 21 _))
    · exact False.elim (elim_29 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_47 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_59 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_71 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_89 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_101 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_107 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_113 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_131 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_137 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_149 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_167 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_173 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_179 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_191 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_197 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_227 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_233 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_239 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_251 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
    · exact False.elim (elim_257 hP E hm22 he2 hev hno5 h3P h5P h5c T3)
  · exact le_trans (by omega : padicValNat 2 n ≤ 21) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H2_R1
