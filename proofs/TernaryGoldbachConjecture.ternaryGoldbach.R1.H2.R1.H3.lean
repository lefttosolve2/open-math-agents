import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1
import Mathlib

namespace AuxGoldbachSlice3

def P997 : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
def G60 : ℕ := 307444891294245705
def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
def sp1 : List ℕ := [233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]
def smallPrimes : List ℕ := sp0 ++ sp1

def pl0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433]
def pl1 : List ℕ := [439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
def primesLE997 : List ℕ := pl0 ++ pl1

def checkTrial (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p - 2)).all (fun d => decide (¬ d ∣ p))

lemma prime_of_checkTrial {p : ℕ} (h : checkTrial p = true) : Nat.Prime p := by
  simp only [checkTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'] at h
  by_contra hnp
  have hgt1 : 1 < p := by omega
  set r := p.minFac
  have hrp : r.Prime := Nat.minFac_prime hgt1.ne'
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self hgt1.le hnp
  have hr2 : 2 ≤ r := hrp.two_le
  have h2r : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr2
  have hr_lt : r < p := by omega
  exact h.2 r ⟨r - 2, by omega, by omega⟩ hr_dvd

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem pl_all_prime_ok : primesLE997.all checkTrial = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem sp_all_prime_ok : smallPrimes.all checkTrial = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem pl_dvd_P997 : primesLE997.all (fun p => decide (p ∣ P997)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fin1009_in_pl : (List.range 1009).all (fun r => decide (checkTrial r = true → r ∈ primesLE997)) = true := by
  decide +kernel

lemma primesLE997_complete (r : ℕ) (hr : r < 1009) (hp : r.Prime) : r ∣ P997 := by
  have htr : checkTrial r = true := by
    simp only [checkTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range']
    refine ⟨hp.two_le, fun d ⟨i, hi, hdi⟩ hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h1 | hself <;> omega
  have hmem_im := of_decide_eq_true (List.all_eq_true.mp fin1009_in_pl r (List.mem_range.mpr hr)) htr
  exact of_decide_eq_true (List.all_eq_true.mp pl_dvd_P997 r hmem_im)

def fastPrime (q : ℕ) : Bool :=
  if Nat.ble q 997 then primesLE997.any (Nat.beq q)
  else Nat.ble q 1018080 && Nat.beq (Nat.gcd q G60) 1 && Nat.beq (Nat.gcd q P997) 1

lemma prime_of_fastPrime {q : ℕ} (h : fastPrime q = true) : Nat.Prime q := by
  unfold fastPrime at h
  split_ifs at h with hle
  · simp only [List.any_eq_true, Nat.beq_eq] at h
    rcases h with ⟨p', hp'_mem, rfl⟩
    exact prime_of_checkTrial (List.all_eq_true.mp pl_all_prime_ok q hp'_mem)
  · simp only [Nat.ble_eq, not_le] at hle
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    rcases h with ⟨⟨hq_le, _⟩, hgcd⟩
    by_contra hnp
    have hgt1 : 1 < q := by omega
    set r := q.minFac
    have hrp : r.Prime := Nat.minFac_prime hgt1.ne'
    have hr_dvd : r ∣ q := Nat.minFac_dvd q
    have hr_sq : r * r ≤ q := by simpa [sq] using Nat.minFac_sq_le_self hgt1.le hnp
    have hr_lt : r < 1009 := by
      by_contra! hge
      have hmul := Nat.mul_le_mul hge hge
      omega
    have hr_P : r ∣ P997 := primesLE997_complete r hr_lt hrp
    have hr_g : r ∣ Nat.gcd q P997 := Nat.dvd_gcd hr_dvd hr_P
    rw [hgcd] at hr_g
    exact Nat.not_lt.mpr (Nat.le_of_dvd zero_lt_one hr_g) hrp.one_lt

def checkGoldbachK (k : ℕ) : Bool :=
  let n := 2 * k
  smallPrimes.any (fun p => Nat.ble (p + 1) n && fastPrime (n - p))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_1 : (List.range' 335001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_2 : (List.range' 355001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_3 : (List.range' 375001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_4 : (List.range' 395001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_5 : (List.range' 415001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_6 : (List.range' 435001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_7 : (List.range' 455001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_8 : (List.range' 475001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_9 : (List.range' 495001 5000).all checkGoldbachK = true := by decide +kernel

lemma all_gb {k : ℕ} (hklo : 335001 ≤ k) (hkhi : k ≤ 500000) : checkGoldbachK k = true := by
  by_cases hk1 : k < 355001
  · exact List.all_eq_true.mp cert_gb_1 k (List.mem_range'.mpr ⟨k - 335001, by omega, by omega⟩)
  ·
    by_cases hk2 : k < 375001
    · exact List.all_eq_true.mp cert_gb_2 k (List.mem_range'.mpr ⟨k - 355001, by omega, by omega⟩)
    ·
      by_cases hk3 : k < 395001
      · exact List.all_eq_true.mp cert_gb_3 k (List.mem_range'.mpr ⟨k - 375001, by omega, by omega⟩)
      ·
        by_cases hk4 : k < 415001
        · exact List.all_eq_true.mp cert_gb_4 k (List.mem_range'.mpr ⟨k - 395001, by omega, by omega⟩)
        ·
          by_cases hk5 : k < 435001
          · exact List.all_eq_true.mp cert_gb_5 k (List.mem_range'.mpr ⟨k - 415001, by omega, by omega⟩)
          ·
            by_cases hk6 : k < 455001
            · exact List.all_eq_true.mp cert_gb_6 k (List.mem_range'.mpr ⟨k - 435001, by omega, by omega⟩)
            ·
              by_cases hk7 : k < 475001
              · exact List.all_eq_true.mp cert_gb_7 k (List.mem_range'.mpr ⟨k - 455001, by omega, by omega⟩)
              ·
                by_cases hk8 : k < 495001
                · exact List.all_eq_true.mp cert_gb_8 k (List.mem_range'.mpr ⟨k - 475001, by omega, by omega⟩)
                ·
                  exact List.all_eq_true.mp cert_gb_9 k (List.mem_range'.mpr ⟨k - 495001, by omega, by omega⟩)

end AuxGoldbachSlice3

theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1.H3 := by
  intro n hlo hhi ⟨k, hk⟩
  open AuxGoldbachSlice3 in
  have h2k : n = 2 * k := by omega
  have hok := all_gb (k := k) (by omega) (by omega)
  simp only [checkGoldbachK, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨p, hp_mem, hplt, hfq⟩
  have hp : Nat.Prime p := prime_of_checkTrial (List.all_eq_true.mp sp_all_prime_ok p hp_mem)
  have hq : Nat.Prime (2 * k - p) := prime_of_fastPrime hfq
  exact ⟨p, 2 * k - p, hp, hq, by omega⟩
