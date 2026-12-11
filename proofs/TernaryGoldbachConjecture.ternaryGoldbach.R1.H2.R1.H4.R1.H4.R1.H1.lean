import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1
import Mathlib

namespace AuxGoldbachSlice1

def P1733 : ℕ := 307360544345590823899550745757780775238264271016205344757454583285713968735224640942989161341631848684740846420515753081759625011954068413442735806414699533869889937667932466838952065016519275921558571931379094250830515928937660551534829197958743172633016983725383081552874932086211624818950618113416381489277159695294865270034655484486496881779654256586462495602115684896887588507794561771765729238464946952653178264783379483564141589506911670390708171193546270464785439847267972447216532703500466906453534405088836746570377955966820564621215524360412613752496322343992778370728897926696502657841890655559589549627778441590983266837993953612635131293246683806438570251123413722924508713812094168411702427507696671383093901916592364490
def G60 : ℕ := 307444891294245705
def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]
def sp1 : List ℕ := [317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]
def smallPrimes : List ℕ := sp0 ++ sp1

def pl0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349]
def pl1 : List ℕ := [353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809]
def pl2 : List ℕ := [811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291]
def pl3 : List ℕ := [1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733]
def primesLE1733 : List ℕ := pl0 ++ pl1 ++ pl2 ++ pl3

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
private theorem pl_all_prime_ok : primesLE1733.all checkTrial = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem sp_all_prime_ok : smallPrimes.all checkTrial = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem pl_dvd_P1733 : primesLE1733.all (fun p => decide (p ∣ P1733)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem fin1741_in_pl : (List.range 1741).all (fun r => decide (checkTrial r = true → r ∈ primesLE1733)) = true := by
  decide +kernel

lemma primesLE1733_complete (r : ℕ) (hr : r < 1741) (hp : r.Prime) : r ∣ P1733 := by
  have htr : checkTrial r = true := by
    simp only [checkTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range']
    refine ⟨hp.two_le, fun d ⟨i, hi, hdi⟩ hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with h1 | hself <;> omega
  have hmem_im := of_decide_eq_true (List.all_eq_true.mp fin1741_in_pl r (List.mem_range.mpr hr)) htr
  exact of_decide_eq_true (List.all_eq_true.mp pl_dvd_P1733 r hmem_im)

def fastPrime (q : ℕ) : Bool :=
  if Nat.ble q 1733 then primesLE1733.any (Nat.beq q)
  else Nat.ble q 3031080 && Nat.beq (Nat.gcd q G60) 1 && Nat.beq (Nat.gcd q P1733) 1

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
    have hr_lt : r < 1741 := by
      by_contra! hge
      have hmul := Nat.mul_le_mul hge hge
      omega
    have hr_P : r ∣ P1733 := primesLE1733_complete r hr_lt hrp
    have hr_g : r ∣ Nat.gcd q P1733 := Nat.dvd_gcd hr_dvd hr_P
    rw [hgcd] at hr_g
    exact Nat.not_lt.mpr (Nat.le_of_dvd zero_lt_one hr_g) hrp.one_lt

def checkGoldbachK (k : ℕ) : Bool :=
  let n := 2 * k
  smallPrimes.any (fun p => Nat.ble (p + 1) n && fastPrime (n - p))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_1 : (List.range' 1000001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_2 : (List.range' 1020001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_3 : (List.range' 1040001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_4 : (List.range' 1060001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_5 : (List.range' 1080001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_6 : (List.range' 1100001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_7 : (List.range' 1120001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_8 : (List.range' 1140001 20000).all checkGoldbachK = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_gb_9 : (List.range' 1160001 10000).all checkGoldbachK = true := by decide +kernel

lemma all_gb {k : ℕ} (hklo : 1000001 ≤ k) (hkhi : k ≤ 1170000) : checkGoldbachK k = true := by
  by_cases hk1 : k < 1020001
  · exact List.all_eq_true.mp cert_gb_1 k (List.mem_range'.mpr ⟨k - 1000001, by omega, by omega⟩)
  ·
    by_cases hk2 : k < 1040001
    · exact List.all_eq_true.mp cert_gb_2 k (List.mem_range'.mpr ⟨k - 1020001, by omega, by omega⟩)
    ·
      by_cases hk3 : k < 1060001
      · exact List.all_eq_true.mp cert_gb_3 k (List.mem_range'.mpr ⟨k - 1040001, by omega, by omega⟩)
      ·
        by_cases hk4 : k < 1080001
        · exact List.all_eq_true.mp cert_gb_4 k (List.mem_range'.mpr ⟨k - 1060001, by omega, by omega⟩)
        ·
          by_cases hk5 : k < 1100001
          · exact List.all_eq_true.mp cert_gb_5 k (List.mem_range'.mpr ⟨k - 1080001, by omega, by omega⟩)
          ·
            by_cases hk6 : k < 1120001
            · exact List.all_eq_true.mp cert_gb_6 k (List.mem_range'.mpr ⟨k - 1100001, by omega, by omega⟩)
            ·
              by_cases hk7 : k < 1140001
              · exact List.all_eq_true.mp cert_gb_7 k (List.mem_range'.mpr ⟨k - 1120001, by omega, by omega⟩)
              ·
                by_cases hk8 : k < 1160001
                · exact List.all_eq_true.mp cert_gb_8 k (List.mem_range'.mpr ⟨k - 1140001, by omega, by omega⟩)
                ·
                  exact List.all_eq_true.mp cert_gb_9 k (List.mem_range'.mpr ⟨k - 1160001, by omega, by omega⟩)

end AuxGoldbachSlice1

theorem OMA.solution : OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro n hlo hhi ⟨k, hk⟩
  open AuxGoldbachSlice1 in
  have h2k : n = 2 * k := by omega
  have hok := all_gb (k := k) (by omega) (by omega)
  simp only [checkGoldbachK, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨p, hp_mem, hplt, hfq⟩
  have hp : Nat.Prime p := prime_of_checkTrial (List.all_eq_true.mp sp_all_prime_ok p hp_mem)
  have hq : Nat.Prime (2 * k - p) := prime_of_fastPrime hfq
  exact ⟨p, 2 * k - p, hp, hq, by omega⟩
