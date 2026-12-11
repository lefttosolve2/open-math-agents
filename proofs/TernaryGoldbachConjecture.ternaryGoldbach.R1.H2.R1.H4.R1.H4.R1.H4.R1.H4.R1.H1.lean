import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace AuxGoldbachSlice1

def P2239 : ℕ := 1650094686639115807636073498887520442009920539380692422032745885916871958293738459547833126325252903776858599843409021554432446397572500358907620774826270074850794995450196689764010582806702027304454810303917534859534045651679452768252547153189321647046390051759795933269500137214506927557148820982176839481338357570720340820322369876732408919979024327879271865073108317789001837477048030193228267838706240836589079376547702932514040090443934746057777750079139212468068963110003801570446639183806666961709270984256439216063914045675578272072694726139475621500435224078999303132686889575905973520850757069577625769923094621925466426750448674003403018334736390562501027368682949934686251779619264122296677551833619923903359126814041099088700803355868773032887918209689525488512378190877571211343628510327549546857168302136893203853154955852159833046274618848122290709192875729987518455010131514066049664455258805164099680309766394214756748274090
def G60 : ℕ := 307444891294245705
def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349]
def sp1 : List ℕ := [353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809]
def smallPrimes : List ℕ := sp0 ++ sp1

def pl0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]
def pl1 : List ℕ := [317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733]
def pl2 : List ℕ := [739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187]
def pl3 : List ℕ := [1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657]
def pl4 : List ℕ := [1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239]
def primesLE2239 : List ℕ := pl0 ++ pl1 ++ pl2 ++ pl3 ++ pl4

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
  exact h.2 r ⟨r - 2, by omega, by omega⟩ hr_dvd

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem pl_all_prime_ok : primesLE2239.all checkTrial = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem sp_all_prime_ok : smallPrimes.all checkTrial = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem pl_dvd_P2239 : primesLE2239.all (fun p => decide (p ∣ P2239)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fin2243_in_pl : (List.range 2243).all (fun r => decide (checkTrial r = true → r ∈ primesLE2239)) = true := by
  decide +kernel

lemma primesLE2239_complete (r : ℕ) (hr : r < 2243) (hp : r.Prime) : r ∣ P2239 := by
  have htr : checkTrial r = true := by
    simp only [checkTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range']
    refine ⟨hp.two_le, fun d ⟨i, hi, hdi⟩ hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h1 | hself <;> omega
  have hmem_im := of_decide_eq_true (List.all_eq_true.mp fin2243_in_pl r (List.mem_range.mpr hr)) htr
  exact of_decide_eq_true (List.all_eq_true.mp pl_dvd_P2239 r hmem_im)

def fastPrime (q : ℕ) : Bool :=
  if Nat.ble q 2239 then primesLE2239.any (Nat.beq q)
  else Nat.ble q 5031048 && Nat.beq (Nat.gcd q G60) 1 && Nat.beq (Nat.gcd q P2239) 1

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
    have hr_lt : r < 2243 := by
      by_contra! hge
      have hmul := Nat.mul_le_mul hge hge
      omega
    have hr_P : r ∣ P2239 := primesLE2239_complete r hr_lt hrp
    have hr_g : r ∣ Nat.gcd q P2239 := Nat.dvd_gcd hr_dvd hr_P
    rw [hgcd] at hr_g
    exact Nat.not_lt.mpr (Nat.le_of_dvd zero_lt_one hr_g) hrp.one_lt

def checkGoldbachK (k : ℕ) : Bool :=
  let n := 2 * k
  smallPrimes.any (fun p => Nat.ble (p + 1) n && fastPrime (n - p))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_1 : (List.range' 2000001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_2 : (List.range' 2020001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_3 : (List.range' 2040001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_4 : (List.range' 2060001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_5 : (List.range' 2080001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_6 : (List.range' 2100001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_7 : (List.range' 2120001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_8 : (List.range' 2140001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_9 : (List.range' 2160001 10000).all checkGoldbachK = true := by decide +kernel

lemma all_gb {k : ℕ} (hklo : 2000001 ≤ k) (hkhi : k ≤ 2170000) : checkGoldbachK k = true := by
  by_cases hk1 : k < 2020001
  · exact List.all_eq_true.mp cert_gb_1 k (List.mem_range'.mpr ⟨k - 2000001, by omega, by omega⟩)
  ·
    by_cases hk2 : k < 2040001
    · exact List.all_eq_true.mp cert_gb_2 k (List.mem_range'.mpr ⟨k - 2020001, by omega, by omega⟩)
    ·
      by_cases hk3 : k < 2060001
      · exact List.all_eq_true.mp cert_gb_3 k (List.mem_range'.mpr ⟨k - 2040001, by omega, by omega⟩)
      ·
        by_cases hk4 : k < 2080001
        · exact List.all_eq_true.mp cert_gb_4 k (List.mem_range'.mpr ⟨k - 2060001, by omega, by omega⟩)
        ·
          by_cases hk5 : k < 2100001
          · exact List.all_eq_true.mp cert_gb_5 k (List.mem_range'.mpr ⟨k - 2080001, by omega, by omega⟩)
          ·
            by_cases hk6 : k < 2120001
            · exact List.all_eq_true.mp cert_gb_6 k (List.mem_range'.mpr ⟨k - 2100001, by omega, by omega⟩)
            ·
              by_cases hk7 : k < 2140001
              · exact List.all_eq_true.mp cert_gb_7 k (List.mem_range'.mpr ⟨k - 2120001, by omega, by omega⟩)
              ·
                by_cases hk8 : k < 2160001
                · exact List.all_eq_true.mp cert_gb_8 k (List.mem_range'.mpr ⟨k - 2140001, by omega, by omega⟩)
                ·
                  exact List.all_eq_true.mp cert_gb_9 k (List.mem_range'.mpr ⟨k - 2160001, by omega, by omega⟩)

end AuxGoldbachSlice1

theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro n hlo hhi ⟨k, hk⟩
  open AuxGoldbachSlice1 in
  have h2k : n = 2 * k := by omega
  have hok := all_gb (k := k) (by omega) (by omega)
  simp only [checkGoldbachK, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨p, hp_mem, hplt, hfq⟩
  have hp : Nat.Prime p := prime_of_checkTrial (List.all_eq_true.mp sp_all_prime_ok p hp_mem)
  have hq : Nat.Prime (2 * k - p) := prime_of_fastPrime hfq
  exact ⟨p, 2 * k - p, hp, hq, by omega⟩
