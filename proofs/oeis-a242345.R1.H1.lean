import OMAReductions.R_oeis_a242345_R1

-- Step oeis-a242345.R1.H1: hypothesis H1 of reduction oeis-a242345.R1
-- Credit: @semyonfox
-- H1 := ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ 2000 →     ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod (2 ^ q - q) p

namespace A242345Table

open OMA.S_oeis_a242345

/-- trial division by 2..44, a primality test for numbers below 45 ^ 2 -/
def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range 45).all fun d => d < 2 || n < d * d || n % d != 0

theorem isPrimeB_of_prime {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨decide_eq_true hn.two_le, fun d _ => ?_⟩
  by_cases h1 : d < 2
  · simp [h1]
  by_cases h2 : n < d * d
  · simp [h2]
  have h3 : n % d ≠ 0 := fun h3 => by
    rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h3) with h | h
    · omega
    · subst h
      nlinarith
  simp [h3]

theorem prime_of_isPrimeB {n : ℕ} (h : isPrimeB n = true) (hn : n < 2025) : n.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  have h2 : 2 ≤ n := of_decide_eq_true h2
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : n.minFac * n.minFac ≤ n := by rw [← pow_two]; exact hm
  have hm45 : n.minFac < 45 := by nlinarith
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  have := hall n.minFac (List.mem_range.mpr hm45)
  simp [hmod, show ¬ n < n.minFac * n.minFac by omega, show ¬ n.minFac < 2 by omega] at this

/-- `a` has order exactly `p - 1` mod `p`: Fermat, and no proper power `(p - 1) / d` is one -/
def goodRoot (a p : ℕ) : Bool :=
  a ^ (p - 1) % p == 1 &&
    (List.range p).all fun d => d < 2 || (p - 1) % d != 0 || a ^ ((p - 1) / d) % p != 1

theorem order_of_goodRoot {a p : ℕ} (hp : p.Prime) (h : goodRoot a p = true) :
    orderOf (a : ZMod p) = p - 1 := by
  unfold goodRoot at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, hall⟩ := h
  have h1 : a ^ (p - 1) % p = 1 := by simpa using h1
  have hcast : ∀ k, ((a : ZMod p) ^ k = 1 ↔ a ^ k % p = 1) := fun k => by
    rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
      ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr hp.one_lt.ne']
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  apply orderOf_eq_of_pow_and_pow_div_prime hpos ((hcast _).mpr h1)
  intro r hr hrd hpow
  have hrp : r < p := lt_of_le_of_lt (Nat.le_of_dvd hpos hrd) (by omega)
  have hd := hall r (List.mem_range.mpr hrp)
  have hmod : (p - 1) % r = 0 := Nat.mod_eq_zero_of_dvd hrd
  have hr2 : ¬ r < 2 := by have := hr.two_le; omega
  simp [hmod, (hcast _).mp hpow, hr2] at hd

/-- (p, q): q is the least prime with q and 2 ^ q - q both primitive roots mod p -/
def table : List (ℕ × ℕ) := [(3, 2), (5, 2), (7, 3), (11, 2), (13, 2), (17, 3), (19, 2), (23, 19), (29, 2), (31, 11), (37, 2), (41, 11), (43, 3), (47, 19), (53, 2), (59, 2), (61, 2), (67, 2), (71, 67), (73, 31), (79, 59), (83, 2), (89, 19), (97, 71), (101, 2), (103, 53), (107, 2), (109, 47), (113, 3), (127, 43), (131, 2), (137, 3), (139, 2), (149, 2), (151, 71), (157, 43), (163, 2), (167, 13), (173, 2), (179, 2), (181, 2), (191, 19), (193, 41), (197, 2), (199, 97), (211, 2), (223, 3), (227, 2), (229, 29), (233, 3), (239, 13), (241, 37), (251, 11), (257, 3), (263, 19), (269, 2), (271, 43), (277, 11), (281, 13), (283, 3), (293, 2), (307, 13), (311, 17), (313, 17), (317, 2), (331, 29), (337, 23), (347, 2), (349, 2), (353, 3), (359, 19), (367, 19), (373, 2), (379, 2), (383, 11), (389, 2), (397, 13), (401, 23), (409, 113), (419, 2), (421, 2), (431, 13), (433, 19), (439, 23), (443, 2), (449, 19), (457, 61), (461, 2), (463, 3), (467, 2), (479, 29), (487, 13), (491, 2), (499, 11), (503, 29), (509, 2), (521, 67), (523, 2), (541, 2), (547, 2), (557, 2), (563, 2), (569, 19), (571, 17), (577, 13), (587, 2), (593, 3), (599, 23), (601, 41), (607, 3), (613, 2), (617, 3), (619, 2), (631, 59), (641, 53), (643, 19), (647, 19), (653, 2), (659, 2), (661, 2), (673, 47), (677, 2), (683, 11), (691, 17), (701, 2), (709, 2), (719, 11), (727, 19), (733, 23), (739, 19), (743, 59), (751, 17), (757, 2), (761, 43), (769, 23), (773, 2), (787, 2), (797, 2), (809, 11), (811, 113), (821, 2), (823, 101), (827, 2), (829, 2), (839, 11), (853, 2), (857, 3), (859, 2), (863, 83), (877, 2), (881, 23), (883, 2), (887, 23), (907, 2), (911, 59), (919, 41), (929, 17), (937, 103), (941, 2), (947, 2), (953, 3), (967, 19), (971, 101), (977, 3), (983, 11), (991, 73), (997, 11), (1009, 17), (1013, 3), (1019, 2), (1021, 103), (1031, 71), (1033, 11), (1039, 53), (1049, 17), (1051, 13), (1061, 2), (1063, 31), (1069, 11), (1087, 29), (1091, 2), (1093, 19), (1097, 3), (1103, 11), (1109, 2), (1117, 2), (1123, 2), (1129, 41), (1151, 17), (1153, 19), (1163, 17), (1171, 2), (1181, 31), (1187, 2), (1193, 3), (1201, 17), (1213, 2), (1217, 3), (1223, 31), (1229, 2), (1231, 223), (1237, 2), (1249, 11), (1259, 2), (1277, 2), (1279, 29), (1283, 2), (1289, 13), (1291, 2), (1297, 113), (1301, 2), (1303, 107), (1307, 2), (1319, 17), (1321, 151), (1327, 3), (1361, 43), (1367, 11), (1373, 2), (1381, 2), (1399, 31), (1409, 43), (1423, 19), (1427, 2), (1429, 29), (1433, 3), (1439, 11), (1447, 67), (1451, 2), (1453, 2), (1459, 41), (1471, 47), (1481, 29), (1483, 2), (1487, 19), (1489, 29), (1493, 2), (1499, 2), (1511, 37), (1523, 2), (1531, 2), (1543, 43), (1549, 2), (1553, 3), (1559, 19), (1567, 3), (1571, 2), (1579, 89), (1583, 19), (1597, 11), (1601, 101), (1607, 19), (1609, 29), (1613, 3), (1619, 2), (1621, 2), (1627, 43), (1637, 2), (1657, 11), (1663, 3), (1667, 2), (1669, 2), (1693, 2), (1697, 3), (1699, 11), (1709, 19), (1721, 23), (1723, 17), (1733, 2), (1741, 2), (1747, 2), (1753, 151), (1759, 139), (1777, 29), (1783, 101), (1787, 2), (1789, 37), (1801, 11), (1811, 41), (1823, 31), (1831, 41), (1847, 17), (1861, 2), (1867, 2), (1871, 41), (1873, 41), (1877, 2), (1879, 11), (1889, 11), (1901, 2), (1907, 2), (1913, 3), (1931, 2), (1933, 41), (1949, 2), (1951, 11), (1973, 2), (1979, 2), (1987, 2), (1993, 53), (1997, 2), (1999, 17)]

def checkEntry (e : ℕ × ℕ) : Bool :=
  e.2 < e.1 && isPrimeB e.2 && goodRoot (e.2 % e.1) e.1 && goodRoot ((2 ^ e.2 - e.2) % e.1) e.1

theorem table_ok : table.all checkEntry = true := by
  decide +kernel

theorem table_complete :
    (List.range 2001).all (fun p => p ≤ 2 || !isPrimeB p || (table.map Prod.fst).contains p) = true := by
  decide +kernel

theorem h1 : ∀ p : ℕ, Nat.Prime p → 2 < p → p ≤ 2000 →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsPrimitiveRootMod q p ∧ IsPrimitiveRootMod (2 ^ q - q) p := by
  intro p hp h2 hle
  have hc := List.all_eq_true.mp table_complete p (List.mem_range.mpr (by omega))
  have hmem : p ∈ table.map Prod.fst := by
    simpa [isPrimeB_of_prime hp, show ¬ p ≤ 2 by omega] using hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  have hce := List.all_eq_true.mp table_ok e he
  unfold checkEntry at hce
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hce
  obtain ⟨⟨⟨hlt, hq⟩, hg1⟩, hg2⟩ := hce
  refine ⟨e.2, prime_of_isPrimeB hq (by omega), hlt, ?_, ?_⟩
  · unfold IsPrimitiveRootMod
    rw [← ZMod.natCast_mod e.2 e.1]
    exact order_of_goodRoot hp hg1
  · unfold IsPrimitiveRootMod
    rw [← ZMod.natCast_mod (2 ^ e.2 - e.2) e.1]
    exact order_of_goodRoot hp hg2

end A242345Table

theorem OMA.solution : OMA.R_oeis_a242345_R1.H1 := A242345Table.h1
