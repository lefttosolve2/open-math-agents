import OMAReductions.R_mse_4887134_R1_H2_R2_H2_R1

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e48e3a30f67b78332dcf335a41e78a16e0fded7/reductions/mse-4887134.R1.H2.R2.H2.R1.lean (multiplicative-order argument and prior classes)

namespace OMA.R_mse_4887134_R1_H2_R2_H2_R1_H2_R1

private def Old (k : ℕ) : Prop :=
  k % 10 ≠ 7 ∧ k % 18 ≠ 14 ∧ k % 28 ≠ 9 ∧ k % 36 ≠ 28 ∧
  k % 52 ≠ 9 ∧ k % 58 ≠ 37 ∧ k % 60 ≠ 24 ∧ k % 66 ≠ 60 ∧
  k % 39 ≠ 29 ∧ k % 82 ≠ 51 ∧ k % 100 ≠ 81 ∧ k % 51 ≠ 42 ∧ k % 106 ≠ 89

private def New (k : ℕ) : Prop :=
  k % 73 ≠ 10 ∧
  k % 102 ≠ 60 ∧
  k % 130 ≠ 123 ∧
  k % 156 ≠ 22 ∧
  k % 138 ≠ 28 ∧
  k % 121 ≠ 20 ∧
  k % 153 ≠ 133 ∧
  k % 117 ≠ 73 ∧
  k % 180 ≠ 34 ∧
  k % 148 ≠ 135 ∧
  k % 166 ≠ 98 ∧
  k % 169 ≠ 142 ∧
  k % 172 ≠ 59 ∧
  k % 183 ≠ 48 ∧
  k % 204 ≠ 91 ∧
  k % 178 ≠ 159

private def Pass (k : ℕ) : Prop := 2^(3*2^k) ≡ 1 [MOD 3*2^k+1]

private structure Row where
  modulus : ℕ
  oddFactor : ℕ
  cofactor : ℕ
  residue : ℕ
  witness : ℕ
  deriving DecidableEq

private def Row.period (row : Row) : ℕ := row.oddFactor * row.cofactor

private def Row.valid (row : Row) : Prop :=
  row.oddFactor.Prime ∧ 5 ≤ row.oddFactor ∧
    (2 : ZMod row.modulus)^row.period = 1 ∧
    (3 : ZMod row.modulus)*2^row.residue+1 = 0 ∧
    (2 : ZMod row.modulus)^row.cofactor ≠ 1

private instance (row : Row) : Decidable row.valid := by unfold Row.valid; infer_instance
private instance (k : ℕ) : Decidable (Old k) := by unfold Old; infer_instance
private instance (k : ℕ) : Decidable (New k) := by unfold New; infer_instance

private def rows : List Row :=
  [ ⟨461, 23, 20, 119, 119⟩,
    ⟨463, 11, 21, 197, 659⟩,
    ⟨467, 233, 2, 249, 249⟩,
    ⟨491, 7, 70, 415, 415⟩,
    ⟨509, 127, 4, 245, 245⟩,
    ⟨523, 29, 18, 486, 486⟩,
    ⟨541, 5, 108, 166, 706⟩,
    ⟨547, 13, 42, 390, 936⟩,
    ⟨557, 139, 4, 399, 955⟩,
    ⟨563, 281, 2, 313, 313⟩,
    ⟨587, 293, 2, 401, 2159⟩,
    ⟨607, 101, 3, 124, 124⟩,
    ⟨613, 17, 36, 192, 1416⟩,
    ⟨619, 103, 6, 234, 234⟩,
    ⟨643, 107, 2, 146, 360⟩,
    ⟨653, 163, 4, 535, 535⟩,
    ⟨659, 47, 14, 143, 143⟩,
    ⟨661, 11, 60, 420, 420⟩,
    ⟨677, 13, 52, 535, 1211⟩,
    ⟨701, 7, 100, 621, 621⟩,
    ⟨709, 59, 12, 182, 182⟩,
    ⟨751, 5, 75, 64, 814⟩,
    ⟨757, 7, 108, 294, 294⟩,
    ⟨773, 193, 4, 365, 365⟩,
    ⟨787, 131, 6, 480, 2838⟩,
    ⟨797, 199, 4, 631, 631⟩,
    ⟨821, 41, 20, 609, 609⟩,
    ⟨823, 137, 3, 35, 35⟩,
    ⟨827, 59, 14, 157, 983⟩,
    ⟨829, 23, 36, 38, 38⟩,
    ⟨853, 71, 12, 804, 1656⟩,
    ⟨859, 13, 66, 310, 310⟩,
    ⟨877, 73, 12, 628, 628⟩,
    ⟨907, 151, 6, 158, 1064⟩,
    ⟨947, 43, 22, 505, 505⟩,
    ⟨967, 23, 21, 432, 432⟩,
    ⟨991, 11, 45, 303, 303⟩,
    ⟨997, 83, 4, 52, 52⟩,
    ⟨1009, 7, 72, 195, 699⟩,
    ⟨1019, 509, 2, 569, 2605⟩,
    ⟨1021, 17, 20, 160, 160⟩,
    ⟨1039, 173, 3, 302, 1340⟩,
    ⟨1061, 53, 20, 363, 363⟩,
    ⟨1063, 59, 9, 38, 1100⟩,
    ⟨1087, 181, 3, 346, 346⟩,
    ⟨1091, 109, 10, 25, 25⟩,
    ⟨1093, 13, 28, 286, 650⟩,
    ⟨1109, 277, 4, 335, 335⟩,
    ⟨1117, 31, 36, 570, 1686⟩,
    ⟨1123, 17, 66, 364, 364⟩,
    ⟨1129, 47, 12, 89, 2345⟩,
    ⟨1171, 13, 90, 430, 1600⟩,
    ⟨1187, 593, 2, 1133, 1133⟩,
    ⟨1201, 5, 60, 191, 191⟩,
    ⟨1213, 101, 12, 890, 3314⟩,
    ⟨1229, 307, 4, 11, 11⟩,
    ⟨1231, 41, 15, 191, 1421⟩,
    ⟨1237, 103, 12, 842, 2078⟩,
    ⟨1259, 37, 34, 791, 2049⟩,
    ⟨1277, 29, 44, 1245, 1245⟩,
    ⟨1279, 71, 9, 125, 125⟩,
    ⟨1283, 641, 2, 709, 4555⟩,
    ⟨1291, 43, 30, 568, 3148⟩,
    ⟨1303, 31, 21, 222, 222⟩,
    ⟨1307, 653, 2, 357, 8193⟩,
    ⟨1373, 7, 196, 1103, 1103⟩,
    ⟨1381, 23, 60, 398, 398⟩,
    ⟨1399, 233, 1, 27, 260⟩,
    ⟨1427, 31, 46, 955, 9511⟩,
    ⟨1447, 241, 3, 202, 202⟩,
    ⟨1451, 29, 50, 1353, 7153⟩,
    ⟨1453, 11, 132, 1366, 1366⟩,
    ⟨1483, 19, 78, 940, 940⟩,
    ⟨1489, 31, 24, 479, 479⟩,
    ⟨1493, 373, 4, 623, 623⟩,
    ⟨1499, 107, 14, 601, 601⟩,
    ⟨1523, 761, 2, 575, 3619⟩,
    ⟨1531, 17, 90, 1458, 1458⟩,
    ⟨1543, 257, 3, 468, 2010⟩,
    ⟨1549, 43, 36, 1524, 3072⟩,
    ⟨1567, 29, 27, 26, 26⟩,
    ⟨1571, 157, 10, 1351, 4491⟩,
    ⟨1597, 19, 28, 182, 714⟩,
    ⟨1619, 809, 2, 55, 55⟩,
    ⟨1621, 5, 324, 882, 882⟩,
    ⟨1637, 409, 4, 165, 8345⟩,
    ⟨1663, 277, 3, 617, 1448⟩,
    ⟨1667, 17, 98, 1285, 1285⟩,
    ⟨1669, 139, 12, 1602, 1602⟩,
    ⟨1733, 433, 4, 679, 679⟩,
    ⟨1741, 29, 60, 712, 2452⟩,
    ⟨1747, 97, 18, 694, 694⟩,
    ⟨1759, 293, 3, 159, 1038⟩,
    ⟨1783, 11, 81, 309, 309⟩,
    ⟨1787, 47, 38, 1411, 1411⟩,
    ⟨1867, 311, 6, 546, 546⟩,
    ⟨1873, 13, 72, 329, 329⟩,
    ⟨1877, 67, 28, 147, 2023⟩,
    ⟨1879, 313, 3, 849, 4605⟩,
    ⟨1901, 19, 100, 1871, 1871⟩,
    ⟨1907, 953, 2, 557, 4369⟩,
    ⟨1931, 193, 10, 1791, 1791⟩,
    ⟨1933, 23, 28, 180, 180⟩,
    ⟨1949, 487, 4, 283, 2231⟩,
    ⟨1951, 13, 75, 431, 1406⟩,
    ⟨1973, 29, 68, 105, 105⟩,
    ⟨1979, 43, 46, 1791, 3769⟩,
    ⟨1987, 331, 6, 1904, 9848⟩,
    ⟨1993, 83, 12, 116, 116⟩,
    ⟨1997, 499, 4, 551, 551⟩,
    ⟨2027, 1013, 2, 731, 6809⟩,
    ⟨2029, 13, 156, 1062, 3090⟩,
    ⟨2053, 19, 108, 872, 872⟩,
    ⟨2069, 47, 44, 181, 6385⟩,
    ⟨2083, 347, 6, 1076, 5240⟩,
    ⟨2099, 1049, 2, 681, 2779⟩,
    ⟨2131, 71, 30, 1560, 1560⟩,
    ⟨2137, 89, 12, 548, 548⟩,
    ⟨2161, 5, 216, 85, 85⟩,
    ⟨2179, 11, 66, 570, 1296⟩,
    ⟨2203, 367, 2, 314, 314⟩,
    ⟨2213, 79, 28, 579, 2791⟩,
    ⟨2221, 37, 60, 582, 582⟩,
    ⟨2237, 43, 52, 2203, 4439⟩,
    ⟨2239, 373, 3, 1045, 2164⟩,
    ⟨2243, 59, 38, 975, 975⟩,
    ⟨2251, 5, 150, 642, 642⟩,
    ⟨2267, 103, 22, 857, 14453⟩,
    ⟨2269, 7, 324, 1728, 1728⟩,
    ⟨2287, 127, 3, 247, 1390⟩,
    ⟨2293, 191, 12, 848, 3140⟩,
    ⟨2309, 577, 4, 1973, 1973⟩,
    ⟨2311, 11, 105, 67, 1222⟩,
    ⟨2339, 167, 14, 407, 9759⟩,
    ⟨2341, 13, 60, 766, 766⟩,
    ⟨2357, 31, 76, 2025, 13805⟩,
    ⟨2371, 79, 30, 448, 5188⟩,
    ⟨2377, 11, 108, 245, 2621⟩,
    ⟨2383, 397, 1, 165, 562⟩,
    ⟨2389, 199, 12, 1236, 1236⟩,
    ⟨2437, 29, 84, 104, 12284⟩,
    ⟨2459, 1229, 2, 1785, 4243⟩,
    ⟨2467, 137, 18, 686, 686⟩,
    ⟨2473, 103, 6, 292, 292⟩,
    ⟨2477, 619, 4, 1577, 4053⟩ ]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rows_checked : ∀ row ∈ rows, row.valid ∧ 0 < row.witness ∧
    row.witness % row.period = row.residue ∧ Old row.witness ∧ New row.witness := by
  decide +kernel

private theorem rejects {row : Row} {k : ℕ} (valid : row.valid)
    (hk : k % row.period = row.residue) (pass : Pass k) : False := by
  obtain ⟨hq,hq5,hperiod,hroot,hnontrivial⟩ := valid
  have hpow : (2 : ZMod row.modulus)^k = 2^row.residue := by
    calc
      _ = (2 : ZMod row.modulus)^(row.period*(k/row.period)+k%row.period) :=
        congrArg ((2 : ZMod row.modulus)^·) (Nat.div_add_mod _ _).symm
      _ = _ := by rw [pow_add,pow_mul,hperiod,one_pow,one_mul,hk]
  have hdiv : row.modulus ∣ 3*2^k+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rwa [hpow]
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pass.of_dvd hdiv)
  push_cast at hcast
  have ho₁ := orderOf_dvd_of_pow_eq_one hperiod
  have ho₂ := orderOf_dvd_of_pow_eq_one hcast
  have hc3 : row.oddFactor.Coprime 3 := hq.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt (show 3 < row.oddFactor by omega)) (Nat.le_of_dvd (by decide) h)
  have hc2 : row.oddFactor.Coprime 2 := hq.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt (show 2 < row.oddFactor by omega)) (Nat.le_of_dvd (by decide) h)
  have hc : row.oddFactor.Coprime (orderOf (2 : ZMod row.modulus)) :=
    (hc3.mul_right (hc2.pow_right k)).coprime_dvd_right ho₂
  exact hnontrivial (orderOf_dvd_iff_pow_eq_one.mp (hc.symm.dvd_of_dvd_mul_left ho₁))

private def Avoids (k : ℕ) : Prop := ∀ row ∈ rows, k % row.period ≠ row.residue

private theorem avoids_of_pass {k : ℕ} (h : Pass k) : Avoids k := by
  intro row hm hresidue
  exact rejects (rows_checked row hm).1 hresidue h

/-- The remaining even exponents after the three sieves. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Even k → Old k → New k → Avoids k → Pass k → (3*2^k+1).Prime

/-- The remaining odd exponents after the three sieves. -/
def H2 : Prop := ∀ k : ℕ, 1 < k → Odd k → Old k → New k → Avoids k → Pass k → (3*2^k+1).Prime

theorem main : H1 → H2 → OMA.R_mse_4887134_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hk hold hnew hpass
  by_cases hone : k = 1
  · subst k
    decide +kernel
  have hsv := avoids_of_pass hpass
  rcases Nat.even_or_odd k with h | h
  · exact h1 k hk h hold hnew hsv hpass
  · exact h2 k (by omega) h hold hnew hsv hpass

end OMA.R_mse_4887134_R1_H2_R2_H2_R1_H2_R1
