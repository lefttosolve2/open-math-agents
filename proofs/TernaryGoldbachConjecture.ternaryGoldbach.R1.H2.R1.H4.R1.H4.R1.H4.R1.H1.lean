import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace AuxGoldbachSlice1

def P1999 : ℕ := 289374641962945601852615669686352438557198389101635505921978687533534603184099103356713220245045689382193979028466556623300928386426868641265517885761774500699854169800840685305650571905326393891147443503522793860584071591452879655775734323993447280229950516208168456242859704539545043029470723016883062129865188983307445759944131787563777752236534042838736571825768147309875879568648761848492474692269075737993820510968847059797750137738579680583507041487685017149524627916063644375086068999495298981349776540320796738483271972712449573928869390146878678278551706732964746955815021418849063826580384371871911662113251288424597019051505811657455462629184223235168202635751562718522606516698622396025118884934399326179006093117580004591816199377853876305166538715269486496913965338299018641563718412655206993166415109405802877992948356769154670
def G60 : ℕ := 307444891294245705
def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349]
def sp1 : List ℕ := [353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809]
def smallPrimes : List ℕ := sp0 ++ sp1

def pl0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]
def pl1 : List ℕ := [317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733]
def pl2 : List ℕ := [739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187]
def pl3 : List ℕ := [1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657]
def pl4 : List ℕ := [1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999]
def primesLE1999 : List ℕ := pl0 ++ pl1 ++ pl2 ++ pl3 ++ pl4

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
private theorem pl_all_prime_ok : primesLE1999.all checkTrial = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem sp_all_prime_ok : smallPrimes.all checkTrial = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem pl_dvd_P1999 : primesLE1999.all (fun p => decide (p ∣ P1999)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fin2003_in_pl : (List.range 2003).all (fun r => decide (checkTrial r = true → r ∈ primesLE1999)) = true := by
  decide +kernel

lemma primesLE1999_complete (r : ℕ) (hr : r < 2003) (hp : r.Prime) : r ∣ P1999 := by
  have htr : checkTrial r = true := by
    simp only [checkTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range']
    refine ⟨hp.two_le, fun d ⟨i, hi, hdi⟩ hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h1 | hself <;> omega
  have hmem_im := of_decide_eq_true (List.all_eq_true.mp fin2003_in_pl r (List.mem_range.mpr hr)) htr
  exact of_decide_eq_true (List.all_eq_true.mp pl_dvd_P1999 r hmem_im)

def fastPrime (q : ℕ) : Bool :=
  if Nat.ble q 1999 then primesLE1999.any (Nat.beq q)
  else Nat.ble q 4012008 && Nat.beq (Nat.gcd q G60) 1 && Nat.beq (Nat.gcd q P1999) 1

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
    have hr_lt : r < 2003 := by
      by_contra! hge
      have hmul := Nat.mul_le_mul hge hge
      omega
    have hr_P : r ∣ P1999 := primesLE1999_complete r hr_lt hrp
    have hr_g : r ∣ Nat.gcd q P1999 := Nat.dvd_gcd hr_dvd hr_P
    rw [hgcd] at hr_g
    exact Nat.not_lt.mpr (Nat.le_of_dvd zero_lt_one hr_g) hrp.one_lt

def checkGoldbachK (k : ℕ) : Bool :=
  let n := 2 * k
  smallPrimes.any (fun p => Nat.ble (p + 1) n && fastPrime (n - p))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_1 : (List.range' 1500001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_2 : (List.range' 1520001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_3 : (List.range' 1540001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_4 : (List.range' 1560001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_5 : (List.range' 1580001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_6 : (List.range' 1600001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_7 : (List.range' 1620001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_8 : (List.range' 1640001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_9 : (List.range' 1660001 10000).all checkGoldbachK = true := by decide +kernel

lemma all_gb {k : ℕ} (hklo : 1500001 ≤ k) (hkhi : k ≤ 1670000) : checkGoldbachK k = true := by
  by_cases hk1 : k < 1520001
  · exact List.all_eq_true.mp cert_gb_1 k (List.mem_range'.mpr ⟨k - 1500001, by omega, by omega⟩)
  ·
    by_cases hk2 : k < 1540001
    · exact List.all_eq_true.mp cert_gb_2 k (List.mem_range'.mpr ⟨k - 1520001, by omega, by omega⟩)
    ·
      by_cases hk3 : k < 1560001
      · exact List.all_eq_true.mp cert_gb_3 k (List.mem_range'.mpr ⟨k - 1540001, by omega, by omega⟩)
      ·
        by_cases hk4 : k < 1580001
        · exact List.all_eq_true.mp cert_gb_4 k (List.mem_range'.mpr ⟨k - 1560001, by omega, by omega⟩)
        ·
          by_cases hk5 : k < 1600001
          · exact List.all_eq_true.mp cert_gb_5 k (List.mem_range'.mpr ⟨k - 1580001, by omega, by omega⟩)
          ·
            by_cases hk6 : k < 1620001
            · exact List.all_eq_true.mp cert_gb_6 k (List.mem_range'.mpr ⟨k - 1600001, by omega, by omega⟩)
            ·
              by_cases hk7 : k < 1640001
              · exact List.all_eq_true.mp cert_gb_7 k (List.mem_range'.mpr ⟨k - 1620001, by omega, by omega⟩)
              ·
                by_cases hk8 : k < 1660001
                · exact List.all_eq_true.mp cert_gb_8 k (List.mem_range'.mpr ⟨k - 1640001, by omega, by omega⟩)
                ·
                  exact List.all_eq_true.mp cert_gb_9 k (List.mem_range'.mpr ⟨k - 1660001, by omega, by omega⟩)

end AuxGoldbachSlice1

theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro n hlo hhi ⟨k, hk⟩
  open AuxGoldbachSlice1 in
  have h2k : n = 2 * k := by omega
  have hok := all_gb (k := k) (by omega) (by omega)
  simp only [checkGoldbachK, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨p, hp_mem, hplt, hfq⟩
  have hp : Nat.Prime p := prime_of_checkTrial (List.all_eq_true.mp sp_all_prime_ok p hp_mem)
  have hq : Nat.Prime (2 * k - p) := prime_of_fastPrime hfq
  exact ⟨p, 2 * k - p, hp, hq, by omega⟩
