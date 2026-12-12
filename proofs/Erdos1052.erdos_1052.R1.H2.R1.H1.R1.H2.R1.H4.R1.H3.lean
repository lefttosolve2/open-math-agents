import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H3:
-- Hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1

/-!
# Shorter proof of step H3

The original proof and seven prime-chain exclusions are by.
The z = 11 branch uses the forced chain 7321 -> 523 -> 131.
For odd a, both 2^a+1 and 131+1 supply the simple prime 3.
For even a, a prime q = 2 mod 3 dividing 2^a+1 must be 1 mod 4,
so q is neither 11 nor 131; q+1 and 131+1 again give two sources of 3.
This replaces the original weighted estimate and preserves the exact target.
Related parity argument:, pull request #39771.
-/

namespace OMA.H3Proof

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1 hiding H1 H2 H3 H4 main

private theorem hK_singleton {z e : ℕ} (hz : z.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := by
  intro c hc hcd
  rw [Finset.mem_singleton]
  exact (Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd)


private theorem p_53699 : Nat.Prime 53699 := by norm_num

private theorem p_71917 : Nat.Prime 71917 := by norm_num

private theorem p_77969 : Nat.Prime 77969 := by norm_num

private theorem p_143833 : Nat.Prime 143833 := by norm_num

private theorem p_145517 : Nat.Prime 145517 := by norm_num

private theorem p_696617 : Nat.Prime 696617 := by norm_num

private theorem p_1935371 : Nat.Prime 1935371 := by norm_num

theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

private theorem p_11384189 : Nat.Prime 11384189 := lc 2 [2, 2, 53, 53699] (by norm_num [p_53699])

private theorem p_16718809 : Nat.Prime 16718809 := lc 22 [2, 2, 2, 3, 696617] (by norm_num [p_696617])

private theorem p_61931873 : Nat.Prime 61931873 := lc 3 [2, 2, 2, 2, 2, 1935371] (by norm_num [p_1935371])

private theorem p_126667477 : Nat.Prime 126667477 := lc 2 [2, 2, 3, 3, 3, 3, 13, 17, 29, 61]

private theorem p_220899323 : Nat.Prime 220899323 := lc 2 [2, 7, 29, 101, 5387]

private theorem p_432599183 : Nat.Prime 432599183 := lc 5 [2, 19, 11384189] (by norm_num [p_11384189])

private theorem p_506669909 : Nat.Prime 506669909 := lc 2 [2, 2, 126667477] (by norm_num [p_126667477])

private theorem p_727426751 : Nat.Prime 727426751 := lc 7 [2, 5, 5, 5, 23, 73, 1733]

private theorem p_3534389167 : Nat.Prime 3534389167 := lc 6 [2, 3, 7, 11, 61, 83, 1511]

private theorem p_3852708091 : Nat.Prime 3852708091 := lc 7 [2, 3, 5, 7, 11, 19, 41, 2141]

private theorem p_6921586927 : Nat.Prime 6921586927 := lc 5 [2, 3, 3, 23, 16718809] (by norm_num [p_16718809])

private theorem p_7705416181 : Nat.Prime 7705416181 := lc 24 [2, 2, 3, 5, 7, 11, 19, 41, 2141]

private theorem p_11488517041 : Nat.Prime 11488517041 := lc 38 [2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 29, 97]

private theorem p_13843173853 : Nat.Prime 13843173853 := lc 2 [2, 2, 3, 3, 23, 16718809] (by norm_num [p_16718809])

private theorem p_15410832361 : Nat.Prime 15410832361 := lc 13 [2, 2, 2, 3, 5, 7, 11, 19, 41, 2141]

private theorem p_16003388521 : Nat.Prime 16003388521 := lc 11 [2, 2, 2, 3, 3, 5, 7, 251, 25301]

private theorem p_16969333201 : Nat.Prime 16969333201 := lc 13 [2, 2, 2, 2, 3, 5, 5, 19, 101, 7369]

private theorem p_22977034081 : Nat.Prime 22977034081 := lc 31 [2, 2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 29, 97]

private theorem p_32006777041 : Nat.Prime 32006777041 := lc 11 [2, 2, 2, 2, 3, 3, 5, 7, 251, 25301]

private theorem p_33938666401 : Nat.Prime 33938666401 := lc 29 [2, 2, 2, 2, 2, 3, 5, 5, 19, 101, 7369]

private theorem p_38506913083 : Nat.Prime 38506913083 := lc 2 [2, 3, 3, 3, 11, 41, 67, 23599]

private theorem p_67877332801 : Nat.Prime 67877332801 := lc 14 [2, 2, 2, 2, 2, 2, 3, 5, 5, 19, 101, 7369]

private theorem p_110745390823 : Nat.Prime 110745390823 := lc 3 [2, 3, 11, 31, 1291, 41927]

private theorem p_303957468361 : Nat.Prime 303957468361 := lc 11 [2, 2, 2, 3, 3, 5, 7, 7, 13, 17, 77969] (by norm_num [p_77969])

private theorem p_539096783161 : Nat.Prime 539096783161 := lc 7 [2, 2, 2, 3, 5, 13, 17, 509, 39937]

private theorem p_1550435471521 : Nat.Prime 1550435471521 := lc 11 [2, 2, 2, 2, 2, 3, 5, 13, 17, 83, 293, 601]

private theorem kill_419 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 419 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 419 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (hK_singleton (z := 419) (e := e) (by norm_num)) E
  have hD : 1 + 419 ^ 4 ∣ 1 + 419 ^ e := one_add_pow_dvd_of_odd_mul he
  have hp_15410832361 : 15410832361 ∈ P := S7 15410832361 p_15410832361 (by norm_num) (by simp) ((by norm_num : 15410832361 ∣ 1 + 419 ^ 4).trans hD)
  have hp_7705416181 : 7705416181 ∈ P := S1 7705416181 p_7705416181 (by norm_num) (by simp) 15410832361 hp_15410832361 (by norm_num)
  have hp_3852708091 : 3852708091 ∈ P := S1 3852708091 p_3852708091 (by norm_num) (by simp) 7705416181 hp_7705416181 (by norm_num)
  have hp_6619 : 6619 ∈ P := S1 6619 (by norm_num) (by norm_num) (by simp) 3852708091 hp_3852708091 (by norm_num)
  have hp_145517 : 145517 ∈ P := S1 145517 p_145517 (by norm_num) (by simp) 3852708091 hp_3852708091 (by norm_num)
  have hp_5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (by simp) 6619 hp_6619 (by norm_num)
  have hEq := S3 3 (by norm_num) (by norm_num) (by simp) 145517 hp_145517 5 hp_5 (by norm_num) (by norm_num)
  omega

private theorem kill_463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 463 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 463 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (hK_singleton (z := 463) (e := e) (by norm_num)) E
  have hD : 1 + 463 ^ 4 ∣ 1 + 463 ^ e := one_add_pow_dvd_of_odd_mul he
  have hp_22977034081 : 22977034081 ∈ P := S7 22977034081 p_22977034081 (by norm_num) (by simp) ((by norm_num : 22977034081 ∣ 1 + 463 ^ 4).trans hD)
  have hp_11488517041 : 11488517041 ∈ P := S1 11488517041 p_11488517041 (by norm_num) (by simp) 22977034081 hp_22977034081 (by norm_num)
  have hp_143833 : 143833 ∈ P := S1 143833 p_143833 (by norm_num) (by simp) 11488517041 hp_11488517041 (by norm_num)
  have hp_71917 : 71917 ∈ P := S1 71917 p_71917 (by norm_num) (by simp) 143833 hp_143833 (by norm_num)
  have hp_467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (by simp) 71917 hp_71917 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (by simp) 467 hp_467 (by norm_num)

private theorem kill_503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 503 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 503 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (hK_singleton (z := 503) (e := e) (by norm_num)) E
  have hD : 1 + 503 ^ 4 ∣ 1 + 503 ^ e := one_add_pow_dvd_of_odd_mul he
  have hp_32006777041 : 32006777041 ∈ P := S7 32006777041 p_32006777041 (by norm_num) (by simp) ((by norm_num : 32006777041 ∣ 1 + 503 ^ 4).trans hD)
  have hp_16003388521 : 16003388521 ∈ P := S1 16003388521 p_16003388521 (by norm_num) (by simp) 32006777041 hp_32006777041 (by norm_num)
  have hp_11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (by simp) 16003388521 hp_16003388521 (by norm_num)
  have hp_727426751 : 727426751 ∈ P := S1 727426751 p_727426751 (by norm_num) (by simp) 16003388521 hp_16003388521 (by norm_num)
  have hEq := S3 3 (by norm_num) (by norm_num) (by simp) 11 hp_11 727426751 hp_727426751 (by norm_num) (by norm_num)
  omega

private theorem kill_607 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 607 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 607 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (hK_singleton (z := 607) (e := e) (by norm_num)) E
  have hD : 1 + 607 ^ 4 ∣ 1 + 607 ^ e := one_add_pow_dvd_of_odd_mul he
  have hp_67877332801 : 67877332801 ∈ P := S7 67877332801 p_67877332801 (by norm_num) (by simp) ((by norm_num : 67877332801 ∣ 1 + 607 ^ 4).trans hD)
  have hp_33938666401 : 33938666401 ∈ P := S1 33938666401 p_33938666401 (by norm_num) (by simp) 67877332801 hp_67877332801 (by norm_num)
  have hp_16969333201 : 16969333201 ∈ P := S1 16969333201 p_16969333201 (by norm_num) (by simp) 33938666401 hp_33938666401 (by norm_num)
  have hp_137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (by simp) 16969333201 hp_16969333201 (by norm_num)
  have hp_61931873 : 61931873 ∈ P := S1 61931873 p_61931873 (by norm_num) (by simp) 16969333201 hp_16969333201 (by norm_num)
  have hEq := S3 3 (by norm_num) (by norm_num) (by simp) 137 hp_137 61931873 hp_61931873 (by norm_num) (by norm_num)
  omega

private theorem kill_883 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 883 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 883 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (hK_singleton (z := 883) (e := e) (by norm_num)) E
  have hD : 1 + 883 ^ 4 ∣ 1 + 883 ^ e := one_add_pow_dvd_of_odd_mul he
  have hp_303957468361 : 303957468361 ∈ P := S7 303957468361 p_303957468361 (by norm_num) (by simp) ((by norm_num : 303957468361 ∣ 1 + 883 ^ 4).trans hD)
  have hp_43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (by simp) 303957468361 hp_303957468361 (by norm_num)
  have hp_3534389167 : 3534389167 ∈ P := S1 3534389167 p_3534389167 (by norm_num) (by simp) 303957468361 hp_303957468361 (by norm_num)
  have hp_11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (by simp) 43 hp_43 (by norm_num)
  have hp_220899323 : 220899323 ∈ P := S1 220899323 p_220899323 (by norm_num) (by simp) 3534389167 hp_3534389167 (by norm_num)
  have hEq := S3 3 (by norm_num) (by norm_num) (by simp) 11 hp_11 220899323 hp_220899323 (by norm_num) (by norm_num)
  omega

private theorem kill_1019 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 1019 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1019 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (hK_singleton (z := 1019) (e := e) (by norm_num)) E
  have hD : 1 + 1019 ^ 4 ∣ 1 + 1019 ^ e := one_add_pow_dvd_of_odd_mul he
  have hp_539096783161 : 539096783161 ∈ P := S7 539096783161 p_539096783161 (by norm_num) (by simp) ((by norm_num : 539096783161 ∣ 1 + 1019 ^ 4).trans hD)
  have hp_38506913083 : 38506913083 ∈ P := S1 38506913083 p_38506913083 (by norm_num) (by simp) 539096783161 hp_539096783161 (by norm_num)
  have hp_19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (by simp) 38506913083 hp_38506913083 (by norm_num)
  have hp_506669909 : 506669909 ∈ P := S1 506669909 p_506669909 (by norm_num) (by simp) 38506913083 hp_38506913083 (by norm_num)
  have hEq := S3 5 (by norm_num) (by norm_num) (by simp) 19 hp_19 506669909 hp_506669909 (by norm_num) (by norm_num)
  omega

private theorem kill_1327 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 1327 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1327 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ := facts hP (hK_singleton (z := 1327) (e := e) (by norm_num)) E
  have hD : 1 + 1327 ^ 4 ∣ 1 + 1327 ^ e := one_add_pow_dvd_of_odd_mul he
  have hp_1550435471521 : 1550435471521 ∈ P := S7 1550435471521 p_1550435471521 (by norm_num) (by simp) ((by norm_num : 1550435471521 ∣ 1 + 1327 ^ 4).trans hD)
  have hp_110745390823 : 110745390823 ∈ P := S1 110745390823 p_110745390823 (by norm_num) (by simp) 1550435471521 hp_1550435471521 (by norm_num)
  have hp_13843173853 : 13843173853 ∈ P := S1 13843173853 p_13843173853 (by norm_num) (by simp) 110745390823 hp_110745390823 (by norm_num)
  have hp_6921586927 : 6921586927 ∈ P := S1 6921586927 p_6921586927 (by norm_num) (by simp) 13843173853 hp_13843173853 (by norm_num)
  have hp_432599183 : 432599183 ∈ P := S1 432599183 p_432599183 (by norm_num) (by simp) 6921586927 hp_6921586927 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (by simp) 432599183 hp_432599183 (by norm_num)

private theorem kill_11 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) (hm : 10 ≤ m) : False := by
  obtain ⟨S1, S2, S3, S4, _, _, S7, _⟩ :=
    facts hP (hK_singleton (z := 11) (e := e) (by norm_num)) E
  have hD : 1 + 11 ^ 4 ∣ 1 + 11 ^ e := one_add_pow_dvd_of_odd_mul he
  have hp_7321 : 7321 ∈ P := S7 7321 (by norm_num) (by norm_num) (by simp)
    ((by norm_num : 7321 ∣ 1 + 11 ^ 4).trans hD)
  have hp_523 : 523 ∈ P := S1 523 (by norm_num) (by norm_num) (by simp) 7321 hp_7321 (by norm_num)
  have hp_131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (by simp) 523 hp_523 (by norm_num)
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · have hmEven : Even m := Nat.even_iff.mpr hm0
    have hmod : (2 ^ m + 1) % 3 = 2 := by
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      rw [hk, pow_mul]
      have hp : (2 ^ 2) ^ k % 3 = 1 := by norm_num [Nat.pow_mod]
      omega
    obtain ⟨q, hqp, hqd, hq3⟩ := exists_prime_mod3 _ hmod
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2d : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      have hbad : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hqd
      norm_num at hbad
    have hq4 : q % 4 = 1 := mod_four_of_dvd_one_add_pow_even (p := 2) hqp hq2 hmEven
      (by simpa [add_comm] using hqd)
    have hq11 : q ≠ 11 := by intro h; subst q; norm_num at hq4
    have hqP : q ∈ P := S2 q hqp hq2 (by simpa using hq11) hqd
    have h3q : 3 ∣ q + 1 := by omega
    have hq131 : q = 131 := S3 3 (by norm_num) (by norm_num) (by simp)
      q hqP 131 hp_131 h3q (by norm_num)
    rw [hq131] at hq4
    norm_num at hq4
  · exact S4 3 (by norm_num) (by norm_num) (by simp)
      (three_dvd_two_pow_add_one hm1) 131 hp_131 (by norm_num)

end OMA.H3Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  refine ⟨9, fun n h z hz hS he hzmem _ _ _ _ _ _ _ _ _ _ => ?_⟩
  obtain ⟨hzn, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := by
    intro h2
    subst h2
    simp at hzmem
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
  rcases hzmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_contra hgt
    exact OMA.H3Proof.kill_11 hP E he (by omega)
  · exact (OMA.H3Proof.kill_419 hP E he).elim
  · exact (OMA.H3Proof.kill_463 hP E he).elim
  · exact (OMA.H3Proof.kill_503 hP E he).elim
  · exact (OMA.H3Proof.kill_607 hP E he).elim
  · exact (OMA.H3Proof.kill_883 hP E he).elim
  · exact (OMA.H3Proof.kill_1019 hP E he).elim
  · exact (OMA.H3Proof.kill_1327 hP E he).elim
