import OMAReductions.R_oeis_a103674_R1

private lemma digits_drop (m i : ℕ) :
    (Nat.digits 2 m).drop i = Nat.digits 2 (m / 2 ^ i) := by
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    by_cases hm : m = 0
    · simp [hm]
    · rw [Nat.digits_eq_cons_digits_div (by decide) hm, List.drop_succ_cons, ih,
        Nat.div_div_eq_div_mul, pow_succ']

private lemma binary_contains {m i : ℕ} (h : m / 2 ^ i % 1024 = 720) :
    (Nat.digits 2 720).reverse <:+: (Nat.digits 2 m).reverse := by
  let q := m / 2 ^ i
  have hq : 720 + 1024 * (q / 1024) = q := by
    change q % 1024 = 720 at h
    simpa only [h] using Nat.mod_add_div q 1024
  have hlen : (Nat.digits 2 720).length = 10 := by decide
  have hsplit : Nat.digits 2 q = Nat.digits 2 720 ++ Nat.digits 2 (q / 1024) := by
    symm
    rw [Nat.digits_append_digits (by decide), hlen]
    change Nat.digits 2 (720 + 1024 * (q / 1024)) = _
    rw [hq]
  refine ⟨(Nat.digits 2 (q / 1024)).reverse, ((Nat.digits 2 m).take i).reverse, ?_⟩
  conv_rhs =>
    rw [← List.take_append_drop i (Nat.digits 2 m), digits_drop, hsplit]
  simp [List.reverse_append, List.append_assoc]

-- Least significant bit positions of the occurrences, in order of increasing n.
private def offsets : Array ℕ := #[
  1452, 1303, 1420, 927, 1198, 4636, 1049, 1502, 2220, 3119, 2068, 830, 1168, 2684, 1376, 3044,
  1771, 2032, 1510, 1969, 1105, 1205, 1465, 942, 893, 1483, 4074, 1225, 1107, 1215, 3185, 1961,
  857, 1570, 1613, 1082, 1228, 1156, 2131, 2081, 6515, 923, 1695, 1093, 949, 1158, 917, 1399,
  1040, 2004, 843, 3010, 2541, 1596, 1155, 1509, 2401, 3384, 1747, 4761, 2052, 856, 1084, 1016,
  1788, 1661, 3773, 991, 1701, 3736, 2445, 3309, 2143, 1111, 939, 867, 2293, 1368, 2537, 872,
  919, 1643, 3144, 875, 897, 1848, 889, 2694, 1177, 3096, 1111, 1465, 3753, 2323, 1413, 2389,
  1607, 892, 2152, 4631, 3845, 1062, 1176, 1276, 1581, 1360, 3609, 1601, 2959, 904, 983, 1247,
  1776, 1189, 2513, 2950, 2246, 3401, 4123, 1093, 4516, 1053, 1502, 955, 3345, 2303, 1457, 2282,
  2806, 2787, 1550, 2829, 1078, 2875, 1475, 1135, 2827, 3992, 1279, 1444, 1522, 5490, 3215, 936,
  1700, 3309, 2617, 1246, 982, 942, 2035, 1796, 1241, 1829, 1030, 1410, 1601, 1166, 1110, 1592,
  1181, 955, 2483, 1181, 2591, 959, 1208, 1116, 1950, 993, 1910, 1203, 1921, 1350, 1673, 1463,
  3487, 1141, 2816, 5363, 988, 1216, 3185, 7014, 2676, 2121, 1017, 1034, 988, 2876, 2982, 1931,
  984, 1604, 1309, 2370, 2536, 1121, 2356, 1092, 1011, 1004, 1220, 1498, 1540, 2048, 1738, 1129,
  1182, 1503, 4414, 1450, 1422, 2536, 2593, 1074, 1224, 3868, 1737, 2480, 1371, 1381, 3205, 1053,
  1025, 2701, 2850, 2162, 1234, 2319, 1044, 1122, 4921, 1504, 1354, 2076, 1704, 3515, 1218, 3329,
  4378, 4343, 2378, 1852, 1685, 2352, 2523, 1400, 3768, 1323, 2238, 1139, 1539, 1260, 4006, 1091,
  1276, 1734, 2936, 1054, 1480, 3053, 1356, 2347, 2018, 3205, 1261, 1399, 1218, 1260, 1201, 4954,
  1226, 1710, 1577, 1490, 1089, 3074, 1072, 2818, 2381, 1075, 1497, 2078, 3867, 1207, 1461, 1644,
  1282, 1530, 4015, 3518, 2220, 1184, 2114, 2028, 1652, 1485, 2756, 1486, 1857, 2934, 2630, 1396,
  1395, 1898, 4174, 1535, 1866, 2253, 2664, 1128, 2114, 1794, 4480, 4553, 1710, 1113, 1457, 3425,
  3239, 4582, 3085, 4934, 2052, 1485, 1288, 1594, 1314, 3809, 2765, 1440, 2244, 1168, 1204, 2405,
  3070, 1857, 1882, 1521, 1351, 3195, 1135, 1345, 1252, 1197, 3287, 2776, 1289, 1722, 2152, 4948,
  1369, 5316, 1351, 1366, 2502, 1687, 2611, 1752, 1471, 2155, 1487, 1612, 2131, 1624, 4268, 1380,
  4754, 1351, 2885, 1386, 1203, 4658, 1208, 2643, 3178, 6378, 1799, 5390, 1490, 2151, 1386, 1922,
  1262, 2059, 1636, 2019, 2120, 1698, 1337, 1185, 1815, 2827, 4201, 3675, 2032, 2446, 2270, 1527,
  1218, 1883, 1315, 3443, 1196, 1290, 1364, 1502, 2858, 3317, 2317, 2988, 1637, 1418, 1703, 2010,
  1749, 3237, 1455, 2242, 2138, 1852, 2386, 1502, 2027, 1807, 2534, 2205, 1368, 2022, 1235, 2208,
  1420, 1587, 1868, 4589, 2874, 2220, 3128, 2366, 2769, 1377, 1888, 2384, 2049, 1240, 1916, 1504,
  2248, 3168, 1620, 2055, 2080, 1575, 1591, 2923, 5095, 3213, 1812, 1307, 3939, 1491, 3999, 3271,
  1590, 1429, 2187, 1326, 1958, 1975, 3146, 1368, 1561, 1492, 1987, 4125, 3559, 3433, 1554, 5753,
  1289, 1649, 2309, 1581, 1441, 1541, 1726, 1630, 1490, 2032, 2328, 1565, 2891, 2683, 1366, 1780,
  2703, 1894, 4216, 3840, 1506, 2088, 1623, 1810, 2758, 2150, 1885, 1349, 2708, 3620, 1752, 3788,
  2661, 2446, 3442, 2929, 1309, 3907, 1337, 1328, 3386, 1545, 2442, 1486, 2337, 1435, 1818, 2832,
  3055, 1396, 1548, 1693, 1455, 2678, 1421, 1476, 2164, 4350, 1757, 1404, 1339, 5028, 4770, 1453,
  1876, 1376, 1767, 2157, 2288, 4133, 3670, 1772, 5486, 1347, 6677, 4809, 1668, 2766, 2128, 3305,
  1899, 1820, 4374, 1607, 2407, 1378, 1704, 1495, 2645, 2519, 1362, 1523, 2124, 4836, 2772, 1811,
  3401, 2588, 1746, 1452, 2355, 1543, 1469, 1938, 1461, 3597, 2257, 3299, 1908, 2213, 2385, 1951,
  4140, 1610, 5849, 1479, 3824, 1755, 2033, 1725, 2607, 1629, 4744, 4532, 1846, 2524, 1460, 2257,
  1439, 1505, 1463, 1673, 6844, 1863, 2307, 2916, 1449, 1925, 1705, 3153, 3496, 5055, 2025, 1818,
  2422, 1659, 1740, 3366, 1641, 4396, 1482, 1521, 1812, 1747, 1524, 4542, 2786, 2275, 5326, 1926,
  2328, 1780, 1498, 2412, 3396, 2895, 2717, 1552, 2523, 1442, 1585, 1569, 4133, 3146, 2070, 4488,
  1484, 4061, 4869, 4649, 3137, 1966, 1568, 2148, 2249, 2074, 1647, 1663, 1498, 1898, 3294, 2816,
  1817, 3108, 1987, 5031, 1487, 2644, 3204, 2726, 2242, 4099, 1810, 1989, 2052, 1831, 1764, 1546,
  1944, 2191, 1482, 2741, 4623, 1519, 1778, 2656, 1520, 1646
]

private def offset (n : ℕ) : ℕ := offsets[n - 803]?.getD 0

private def validOffset (n : ℕ) : Bool :=
  decide (n.factorial / 2 ^ offset n % 1024 = 720)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked0 : (List.range' 803 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked1 : (List.range' 853 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked2 : (List.range' 903 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked3 : (List.range' 953 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked4 : (List.range' 1003 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked5 : (List.range' 1053 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked6 : (List.range' 1103 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked7 : (List.range' 1153 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked8 : (List.range' 1203 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked9 : (List.range' 1253 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked10 : (List.range' 1303 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked11 : (List.range' 1353 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked12 : (List.range' 1403 50).all validOffset = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem checked13 : (List.range' 1453 48).all validOffset = true := by decide +kernel

-- Credit: @leo-cheung-itlger
theorem OMA.solution : OMA.R_oeis_a103674_R1.H1 := by
  intro n hlo hhi
  apply binary_contains (i := offset n)
  suffices h : validOffset n = true by simpa [validOffset] using h
  by_cases h0 : n < 853
  · exact (List.all_eq_true.mp checked0) n ((List.mem_range').2 ⟨n - 803, by omega, by omega⟩)
  by_cases h1 : n < 903
  · exact (List.all_eq_true.mp checked1) n ((List.mem_range').2 ⟨n - 853, by omega, by omega⟩)
  by_cases h2 : n < 953
  · exact (List.all_eq_true.mp checked2) n ((List.mem_range').2 ⟨n - 903, by omega, by omega⟩)
  by_cases h3 : n < 1003
  · exact (List.all_eq_true.mp checked3) n ((List.mem_range').2 ⟨n - 953, by omega, by omega⟩)
  by_cases h4 : n < 1053
  · exact (List.all_eq_true.mp checked4) n ((List.mem_range').2 ⟨n - 1003, by omega, by omega⟩)
  by_cases h5 : n < 1103
  · exact (List.all_eq_true.mp checked5) n ((List.mem_range').2 ⟨n - 1053, by omega, by omega⟩)
  by_cases h6 : n < 1153
  · exact (List.all_eq_true.mp checked6) n ((List.mem_range').2 ⟨n - 1103, by omega, by omega⟩)
  by_cases h7 : n < 1203
  · exact (List.all_eq_true.mp checked7) n ((List.mem_range').2 ⟨n - 1153, by omega, by omega⟩)
  by_cases h8 : n < 1253
  · exact (List.all_eq_true.mp checked8) n ((List.mem_range').2 ⟨n - 1203, by omega, by omega⟩)
  by_cases h9 : n < 1303
  · exact (List.all_eq_true.mp checked9) n ((List.mem_range').2 ⟨n - 1253, by omega, by omega⟩)
  by_cases h10 : n < 1353
  · exact (List.all_eq_true.mp checked10) n ((List.mem_range').2 ⟨n - 1303, by omega, by omega⟩)
  by_cases h11 : n < 1403
  · exact (List.all_eq_true.mp checked11) n ((List.mem_range').2 ⟨n - 1353, by omega, by omega⟩)
  by_cases h12 : n < 1453
  · exact (List.all_eq_true.mp checked12) n ((List.mem_range').2 ⟨n - 1403, by omega, by omega⟩)
  exact (List.all_eq_true.mp checked13) n ((List.mem_range').2 ⟨n - 1453, by omega, by omega⟩)
