import OMAStatements.S_arxiv_2208_02623

section ProofImpl

open OMA.S_arxiv_2208_02623
open scoped BigOperators

private def smallPrimes1000 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997
]

private def smallCert : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (3, 1, 109861217, 109861230, 1861947, 2203889),
  (5, 2, 160943791, 160943792, 94888, 95340),
  (7, 2, 194590817, 194591027, 81075, 81309),
  (11, 3, 239789525, 239789528, 83626, 83784),
  (13, 3, 256494878, 256494940, 87693, 87840),
  (17, 4, 283321334, 283321335, 97104, 97242),
  (19, 4, 294443897, 294443899, 102045, 102181),
  (23, 4, 313549417, 313549423, 112032, 112168),
  (29, 4, 336729248, 336729600, 126927, 127065),
  (31, 4, 343397887, 343398747, 131832, 131971),
]

private def bucketCert : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (5, 1, 7, 117, 5, 387120089, 5, 346573591, 6, 415888309, 1216363, 1210692),
  (6, 1, 13, 387, 6, 456434807, 6, 415888309, 7, 485203027, 3524936, 3502349),
  (7, 1, 23, 1417, 7, 525749525, 7, 485203027, 8, 554517745, 10477075, 10407598),
  (8, 1, 43, 5459, 8, 595064243, 8, 554517745, 9, 623832463, 33845033, 33627532),
  (9, 1, 75, 19241, 9, 664378961, 9, 623832463, 10, 693147181, 103633567, 102998834),
  (10, 1, 137, 68699, 10, 733693679, 10, 693147181, 11, 762461899, 334511393, 332549133),
  (11, 1, 255, 258675, 11, 803008397, 11, 762461899, 12, 831776617, 1124515982, 1118314567),
  (12, 1, 464, 938006, 12, 872323115, 12, 831776617, 13, 901091336, 3717125087, 3697736824),
  (13, 1, 872, 3532576, 13, 941637833, 13, 901091336, 14, 970406054, 12815997055, 12752875417),
  (14, 1, 1612, 13061114, 14, 1010952551, 14, 970406054, 15, 1039720772, 43744328914, 43540399125),
  (14, 2, 1539, 12461617, 15, 1062035125, 15, 1039720772, 15, 1080267284, 65954963291, 65861615550),
  (14, 3, 1491, 12054123, 15, 1095682151, 15, 1080267284, 16, 1109035490, 86442368368, 86392490043),
  (14, 4, 1467, 11984769, 16, 1120813792, 16, 1109035490, 16, 1131349845, 106787671591, 106761620656),
  (14, 5, 1430, 11668484, 16, 1140880860, 16, 1131349845, 16, 1149582002, 124747914276, 124737765420),
  (14, 6, 1407, 11429093, 16, 1157586212, 16, 1149582002, 16, 1164997080, 142711237911, 142712589360),
  (14, 7, 1405, 11485979, 16, 1171895815, 16, 1164997080, 17, 1178350208, 162295429895, 162305927845),
  (14, 8, 1380, 11263424, 17, 1184412668, 17, 1178350208, 17, 1190128511, 178547955020, 178566039963),
  (14, 9, 1368, 11096756, 17, 1195535232, 17, 1190128511, 17, 1200664563, 195741343191, 195765980504),
  (14, 10, 1358, 11250314, 17, 1205543577, 17, 1200664563, 17, 1210195581, 213009165970, 213039703651),
  (14, 11, 1347, 11019343, 17, 1214640751, 17, 1210195581, 17, 1218896720, 229378681925, 229414455432),
  (14, 12, 1341, 10981827, 17, 1222978889, 17, 1218896720, 17, 1226900994, 246367959686, 246408698322),
  (14, 13, 1334, 10977718, 17, 1230674910, 17, 1226900994, 17, 1234311798, 262917033700, 262962368411),
  (14, 14, 1316, 10833050, 17, 1237820582, 17, 1234311798, 17, 1241211095, 276819557804, 276868755132),
  (14, 15, 1305, 10586031, 17, 1244489221, 17, 1241211095, 18, 1247664926, 291586511393, 291639453309),
  (14, 16, 1318, 10694006, 18, 1250742090, 18, 1247664926, 18, 1253727388, 311782305431, 311840199570),
  (14, 17, 1289, 10466263, 18, 1256626140, 18, 1253727388, 18, 1259443230, 321756051972, 321816661325),
  (14, 18, 1292, 10593854, 18, 1262183125, 18, 1259443230, 18, 1264849952, 339377821048, 339442478067),
  (14, 19, 1324, 10854196, 18, 1267447498, 18, 1264849952, 18, 1269979281, 364915738373, 364985887254),
  (14, 20, 1281, 10468743, 18, 1272448540, 18, 1269979281, 18, 1274858298, 369549499996, 369621049465),
  (14, 21, 1285, 10427807, 18, 1277211345, 18, 1274858298, 18, 1279510299, 387145828689, 387221214723),
  (14, 22, 1266, 10424036, 18, 1281757580, 18, 1279510299, 18, 1283955476, 397736408906, 397814212132),
  (14, 23, 1280, 10664274, 18, 1286106087, 18, 1283955476, 18, 1288211438, 418552048591, 418634221383),
  (14, 24, 1244, 10184212, 18, 1290273345, 18, 1288211438, 18, 1292293638, 422449759155, 422532932828),
  (14, 25, 1272, 10404218, 18, 1294273857, 18, 1292293638, 18, 1296215712, 448065833090, 448154242540),
  (14, 26, 1275, 10431169, 18, 1298120445, 18, 1296215712, 18, 1299989747, 465228728820, 465320670459),
  (14, 27, 1242, 10060730, 18, 1301824504, 18, 1299989747, 18, 1303626516, 468752736408, 468845471142),
  (14, 28, 1259, 10434785, 18, 1305396202, 18, 1303626516, 18, 1307135653, 491162599762, 491259816325),
  (14, 29, 1256, 10246944, 18, 1308844651, 18, 1307135653, 18, 1310525813, 505600516449, 505700587706),
  (14, 30, 1249, 10177179, 18, 1312178047, 18, 1310525813, 18, 1313804800, 518378318471, 518480856636),
  (14, 31, 1258, 10358630, 18, 1315403785, 18, 1313804800, 19, 1316979644, 537874686547, 537980955566),
  (14, 32, 1232, 10019466, 19, 1318530061, 19, 1316979644, 19, 1320056810, 541980605353, 542088155973),
  (14, 33, 1236, 10167782, 19, 1321560596, 19, 1320056810, 19, 1323042106, 559160099563, 559271047245),
  (14, 34, 1230, 10179564, 19, 1324501984, 19, 1323042106, 19, 1325940860, 571715361037, 571828772843),
  (14, 35, 1252, 10292628, 19, 1327359321, 19, 1325940860, 19, 1328757948, 597351297760, 597469754425),
  (14, 36, 1229, 10129653, 19, 1330137278, 19, 1328757948, 19, 1331497845, 601543459775, 601662695620),
  (14, 37, 1236, 10094242, 19, 1332840145, 19, 1331497845, 19, 1334164670, 620101239812, 620224090895),
  (14, 38, 1194, 9757852, 19, 1335471876, 19, 1334164670, 19, 1336762218, 613690662747, 613812172446),
  (14, 39, 1229, 10151063, 19, 1338036119, 19, 1336762218, 19, 1339293999, 646816383634, 646944368587),
  (14, 40, 1211, 9934461, 19, 1340536249, 19, 1339293999, 19, 1341763260, 652100345753, 652229286726),
  (14, 41, 1233, 10114995, 19, 1342975394, 19, 1341763260, 19, 1344173016, 678996476660, 679130636181),
  (14, 42, 1212, 9960862, 19, 1345356459, 19, 1344173016, 19, 1346526065, 682212425946, 682347116157),
  (14, 43, 1212, 9756468, 19, 1347682145, 19, 1346526065, 19, 1348825017, 696802089448, 696939550858),
  (14, 44, 1227, 9940215, 19, 1349954969, 19, 1348825017, 19, 1351072303, 720371262394, 720513253678),
  (14, 45, 1186, 9722252, 19, 1352177281, 19, 1351072303, 19, 1353270194, 710761649616, 710901624858),
  (14, 46, 1228, 10079424, 19, 1354351277, 19, 1353270194, 19, 1355420815, 750803531391, 750951261360),
  (14, 47, 1209, 9928113, 19, 1356479014, 19, 1355420815, 19, 1357526156, 753799353264, 753947539133),
  (14, 48, 1216, 9950348, 19, 1358562417, 19, 1357526156, 19, 1359588085, 772808888851, 772960671738),
  (14, 49, 1186, 9665424, 19, 1360603296, 19, 1359588085, 19, 1361608356, 768001504490, 768152201231),
  (14, 50, 1222, 9802812, 19, 1362603352, 19, 1361608356, 19, 1363588620, 805898734715, 806056716766),
  (14, 51, 1193, 9789507, 19, 1364564184, 19, 1363588620, 19, 1365530430, 801264462628, 801421378765),
  (14, 52, 1207, 10005675, 19, 1366487301, 19, 1365530430, 19, 1367435251, 825219278955, 825380722118),
  (14, 53, 1199, 9810097, 19, 1368374123, 19, 1367435251, 19, 1369304466, 834017131260, 834180126769),
  (14, 54, 1188, 9656748, 19, 1370225994, 19, 1369304466, 19, 1371139381, 840530320450, 840694413275),
  (14, 55, 1190, 9665666, 19, 1372044182, 19, 1371139381, 19, 1372941234, 856156037288, 856322994313),
  (14, 56, 1200, 9706516, 19, 1373829889, 19, 1372941234, 19, 1374711194, 877638080669, 877809028628),
  (14, 57, 1181, 9602521, 19, 1375584252, 19, 1374711194, 19, 1376450371, 877850453965, 878021235413),
  (14, 58, 1186, 9799304, 19, 1377308349, 19, 1376450371, 19, 1378159817, 895794358049, 895968406737),
  (14, 59, 1165, 9445027, 19, 1379003203, 19, 1378159817, 19, 1379840531, 893648764896, 893822165160),
  (14, 60, 1181, 9709069, 19, 1380669785, 19, 1379840531, 19, 1381493464, 920039617282, 920217882215),
  (14, 61, 38, 10588, 19, 1382309020, 19, 1381493464, 19, 1383119518, 29835589846, 29841364957),
]


private def multMaskPowGen (L p : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
    let m := multMaskPowGen L p r
    let s := p * 2 ^ r
    if s > L then m else (m ||| m * 2 ^ s) % 2 ^ (L + 1)

private def compMaskGen (L : ℕ) : ℕ :=
  smallPrimes1000.foldl (fun acc p =>
    acc ||| ((multMaskPowGen L p 20 * 2 ^ (p * p)) % 2 ^ (L + 1))) 0

private def allIcc3Gen (L : ℕ) : ℕ := (2 ^ (L - 2) - 1) * 2 ^ 3
private def primeMaskGen (L : ℕ) : ℕ := allIcc3Gen L ^^^ (allIcc3Gen L &&& compMaskGen L)
private def primeMask : ℕ := primeMaskGen 1000000

private def repBlocks (period : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | r + 1, x =>
    let y := repBlocks period r x
    y ||| y * 2 ^ (period * 2 ^ r)

private def swarMask (k : ℕ) : ℕ :=
  repBlocks (2 ^ (k + 1)) (19 - k) (2 ^ (2 ^ k) - 1)

private def swarStep (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let w := 2 ^ k
  let m := swarMask k
  let cL := p.1 &&& m
  let cR := (p.1 / 2 ^ w) &&& m
  let sL := p.2 &&& m
  let sR := (p.2 / 2 ^ w) &&& m
  (cL + cR, sL + sR + cR * w)

private def swarAll : ℕ → ℕ × ℕ
  | 0 => (primeMask, 0)
  | k + 1 => swarStep k (swarAll k)

private def swarTableAux : ℕ → ℕ → ℕ × ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | r + 1, k, cur => cur :: swarTableAux r (k + 1) (swarStep k cur)

private def lane (k x j : ℕ) : ℕ := (x / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k)

private def checkLogLo (num den e L : ℕ) : Bool :=
  let two_e := 2 ^ e
  decide (0 < den ∧ den * two_e ≤ num ∧ num ≤ 2 * den * two_e) &&
  let p_u := num - den * two_e
  let q_u := num + den * two_e
  let P_num := 2 * (105 * p_u * q_u^6 + 35 * p_u^3 * q_u^4 + 21 * p_u^5 * q_u^2 + 15 * p_u^7)
  let P_den := 105 * q_u^7
  decide (100 * L * P_den ≤ e * 6931471803 * P_den + 10^10 * P_num)

private def checkLogHi (num den e U : ℕ) : Bool :=
  let two_e := 2 ^ e
  decide (0 < den ∧ den * two_e ≤ num ∧ num ≤ 2 * den * two_e) &&
  let p_u := num - den * two_e
  let q_u := num + den * two_e
  let P_num := 2 * (105 * p_u * q_u^6 + 35 * p_u^3 * q_u^4 + 21 * p_u^5 * q_u^2 + 15 * p_u^7)
  let R_num := 4 * q_u^2 * P_num + 105 * p_u^9
  let R_den := 420 * q_u^9
  decide (e * 6931471808 * R_den + 10^10 * R_num ≤ 100 * U * R_den)

private def expectedBuckets : List (ℕ × ℕ) :=
  ((List.range 9).map fun i => (i + 5, 1)) ++
  ((List.range 61).map fun i => (14, i + 1))

private def okSWAR : Bool :=
  let tbl := swarTableAux 21 0 (primeMask, 0)
  let s20 := tbl.getD 20 (0, 0)
  decide (s20.1 = 78497) &&
  bucketCert.all (fun x =>
    let sk := tbl.getD x.1 (0, 0)
    decide (lane x.1 sk.1 x.2.1 = x.2.2.1 ∧ lane x.1 sk.2 x.2.1 = x.2.2.2.1))

private def okPrimes1000 : Bool :=
  smallPrimes1000.all (fun p => decide (2 ≤ p)) &&
  (List.range 1001).all (fun n =>
    if 2 ≤ n ∧ n ∉ smallPrimes1000 then
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].any (fun q => decide (q < n ∧ q ∣ n))
    else true)

private def okSmallCert : Bool :=
  decide (smallCert.map (·.1) = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]) &&
  smallCert.all (fun (p, e, L_p, U_p, ub_s, lb_s) =>
    checkLogLo p 1 e L_p &&
    checkLogHi p 1 e U_p &&
    decide (108250000 < L_p ∧ 108500000 < U_p) &&
    decide (10^12 * p ≤ ub_s * (L_p - 108250000)) &&
    decide (lb_s * (U_p - 108500000) ≤ 10^12 * p))

private def okBucketCert : Bool :=
  decide (bucketCert.map (fun x => (x.1, x.2.1)) = expectedBuckets) &&
  bucketCert.all (fun (k, j, cnt, locSum, e_c, L_c, e_a, U_a, e_b, U_b, ub_s, lb_s) =>
    let a := j * 2 ^ k
    let b := (j + 1) * 2 ^ k
    let c := (a + b) / 2
    let s := a * cnt + locSum
    let D_lo := L_c - 108250000
    let D_a := U_a - 108500000
    let D_b := U_b - 108500000
    checkLogLo c 1 e_c L_c &&
    checkLogHi a 1 e_a U_a &&
    checkLogHi b 1 e_b U_b &&
    decide (108250000 + 2 * 10^8 ≤ L_c ∧ 108500000 < U_a ∧ 108500000 < U_b) &&
    decide (cnt * a ≤ s ∧ s ≤ cnt * b) &&
    decide (10^12 * (10^8 * cnt * c + (D_lo - 10^8) * s) ≤ ub_s * D_lo^2) &&
    decide (lb_s * (b - a) * D_a * D_b ≤ 10^12 * (a * D_b * (cnt * b - s) + b * D_a * (s - cnt * a))))

private def okTotals : Bool :=
  let totUb := (smallCert.map (·.2.2.2.2.1)).sum + (bucketCert.map (·.2.2.2.2.2.2.2.2.2.2.1)).sum
  let totLb := (smallCert.map (·.2.2.2.2.2)).sum + (bucketCert.map (·.2.2.2.2.2.2.2.2.2.2.2)).sum
  decide (totUb ≤ 3081085747 * 10^4 ∧ 3081085747 * 10^4 ≤ totLb)

private theorem okSWAR_eq : okSWAR = true := by decide +kernel
private theorem okPrimes1000_eq : okPrimes1000 = true := by decide +kernel
private theorem okSmallCert_eq : okSmallCert = true := by decide +kernel
private theorem okBucketCert_eq : okBucketCert = true := by decide +kernel
private theorem okTotals_eq : okTotals = true := by decide +kernel

private lemma getD_swarTableAux (r k i : ℕ) (hi : i < r) :
    (swarTableAux r k (swarAll k)).getD i (0, 0) = swarAll (k + i) := by
  induction r generalizing k i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero => simp [swarTableAux]
    | succ i =>
      simp only [swarTableAux, List.getD_cons_succ]
      have h := ih (k + 1) i (by omega)
      rw [show k + 1 + i = (k + i) + 1 by omega] at h
      rw [show k + (i + 1) = (k + i) + 1 by omega]
      simpa [swarAll] using h

private lemma h_swar_20 : (swarAll 20).1 = 78497 := by
  have h := okSWAR_eq
  unfold okSWAR at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := h.1
  rw [show (primeMask, 0) = swarAll 0 from rfl, getD_swarTableAux 21 0 20 (by norm_num)] at hs
  exact hs

private lemma h_sp_ge_2 : ∀ p ∈ smallPrimes1000, 2 ≤ p := by
  have h := okPrimes1000_eq
  unfold okPrimes1000 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro p hp
  exact of_decide_eq_true (h.1 p hp)

private lemma h_comp_1000 : ∀ n < 1001, 2 ≤ n → n ∉ smallPrimes1000 →
    ∃ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), q < n ∧ q ∣ n := by
  have h := okPrimes1000_eq
  unfold okPrimes1000 at h
  rw [Bool.and_eq_true] at h
  have h2 := h.2
  rw [List.all_eq_true] at h2
  intro n hn1 hn2 hn3
  have hn := h2 n (List.mem_range.mpr hn1)
  rw [if_pos ⟨hn2, hn3⟩] at hn
  simpa only [List.any_eq_true, decide_eq_true_eq] using hn

private lemma h_smallCert_map :
    smallCert.map (·.1) = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by
  have h := okSmallCert_eq
  unfold okSmallCert at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private lemma h_smallCert_all :
    ∀ x ∈ smallCert,
      let (p, e, L_p, U_p, ub_s, lb_s) := x
      checkLogLo p 1 e L_p = true ∧
      checkLogHi p 1 e U_p = true ∧
      108250000 < L_p ∧ 108500000 < U_p ∧
      10^12 * p ≤ ub_s * (L_p - 108250000) ∧
      lb_s * (U_p - 108500000) ≤ 10^12 * p := by
  have h := okSmallCert_eq
  unfold okSmallCert at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro ⟨p, e, L_p, U_p, ub_s, lb_s⟩ hx
  have hr := h.2 _ hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2.1, hr.1.1.2.2, hr.1.2, hr.2⟩

private lemma h_bucketCert_map :
    bucketCert.map (fun x => (x.1, x.2.1)) = expectedBuckets := by
  have h := okBucketCert_eq
  unfold okBucketCert at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private lemma h_bucketCert_all :
    ∀ x ∈ bucketCert,
      let (k, j, cnt, locSum, e_c, L_c, e_a, U_a, e_b, U_b, ub_s, lb_s) := x
      let a := j * 2 ^ k
      let b := (j + 1) * 2 ^ k
      let c := (a + b) / 2
      let s := a * cnt + locSum
      let D_lo := L_c - 108250000
      let D_a := U_a - 108500000
      let D_b := U_b - 108500000
      lane k (swarAll k).1 j = cnt ∧ lane k (swarAll k).2 j = locSum ∧
      checkLogLo c 1 e_c L_c = true ∧
      checkLogHi a 1 e_a U_a = true ∧
      checkLogHi b 1 e_b U_b = true ∧
      108250000 + 2 * 10^8 ≤ L_c ∧ 108500000 < U_a ∧ 108500000 < U_b ∧
      cnt * a ≤ s ∧ s ≤ cnt * b ∧
      10^12 * (10^8 * cnt * c + (D_lo - 10^8) * s) ≤ ub_s * D_lo^2 ∧
      lb_s * (b - a) * D_a * D_b ≤ 10^12 * (a * D_b * (cnt * b - s) + b * D_a * (s - cnt * a)) := by
  have hs := okSWAR_eq
  unfold okSWAR at hs
  rw [Bool.and_eq_true, List.all_eq_true] at hs
  have hb := okBucketCert_eq
  unfold okBucketCert at hb
  rw [Bool.and_eq_true, List.all_eq_true] at hb
  intro x hx
  have hsw := of_decide_eq_true (hs.2 x hx)
  have hrow := hb.2 x hx
  rcases x with ⟨k, j, cnt, locSum, e_c, L_c, e_a, U_a, e_b, U_b, ub_s, lb_s⟩
  have hmem_exp : (k, j) ∈ expectedBuckets := by
    rw [← h_bucketCert_map]; exact List.mem_map_of_mem hx
  have hk_lt : k < 21 := by
    simp only [expectedBuckets, List.mem_append, List.mem_map, List.mem_range] at hmem_exp
    rcases hmem_exp with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;> omega
  have hget : (swarTableAux 21 0 (primeMask, 0)).getD k (0, 0) = swarAll k := by
    rw [show (primeMask, 0) = swarAll 0 from rfl]
    simpa using getD_swarTableAux 21 0 k hk_lt
  rw [hget] at hsw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5, h6⟩, h7, h8⟩, h9⟩, h10⟩
  exact ⟨hsw.1, hsw.2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private lemma h_totals :
    (smallCert.map (·.2.2.2.2.1)).sum + (bucketCert.map (·.2.2.2.2.2.2.2.2.2.2.1)).sum ≤ 3081085747 * 10^4 ∧
    3081085747 * 10^4 ≤ (smallCert.map (·.2.2.2.2.2)).sum + (bucketCert.map (·.2.2.2.2.2.2.2.2.2.2.2)).sum := by
  have h := okTotals_eq
  unfold okTotals at h
  exact of_decide_eq_true h

-- ============================================================
-- Module 3: Sieve & SWAR Correctness Proofs
-- ============================================================

private lemma testBit_mul_two_pow (m s i : ℕ) :
    (m * 2 ^ s).testBit i = (decide (s ≤ i) && m.testBit (i - s)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

private lemma testBit_lt_two_pow {x w i : ℕ} (hx : x < 2 ^ w) (hi : w ≤ i) :
    x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))]
  rfl

private lemma testBit_multMaskPowGen (L p r k : ℕ) (hp : 1 ≤ p) :
    (multMaskPowGen L p r).testBit k = decide (k ≤ L ∧ k < p * 2 ^ r ∧ p ∣ k) := by
  induction r generalizing k with
  | zero =>
    simp only [multMaskPowGen, Nat.pow_zero, Nat.mul_one]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hp0 : 0 < p := hp
      simp [hp0]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have htb : (1 : ℕ).testBit k = false := testBit_lt_two_pow (by norm_num : 1 < 2 ^ 1) hk1
      rw [htb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨_, hkp, hd⟩
      obtain ⟨t, rfl⟩ := hd
      rcases t with _ | t
      · simp at hk0
      · have : p ≤ p * (t + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos t)
        omega
  | succ r ih =>
    simp only [multMaskPowGen]
    split_ifs with hs
    · apply Bool.eq_iff_iff.mpr
      rw [ih]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hk1, hk2, hk3⟩
        exact ⟨hk1, lt_of_lt_of_le hk2 (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))), hk3⟩
      · rintro ⟨hk1, _, hk3⟩
        exact ⟨hk1, by omega, hk3⟩
    · apply Bool.eq_iff_iff.mpr
      rw [Nat.testBit_mod_two_pow, Nat.testBit_lor, ih, testBit_mul_two_pow, ih]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      have hpow : p * 2 ^ (r + 1) = p * 2 ^ r + p * 2 ^ r := by rw [Nat.pow_succ]; ring
      have hd0 : p ∣ p * 2 ^ r := dvd_mul_right p (2 ^ r)
      constructor
      · rintro ⟨hk1, (⟨_, hlt, hd⟩ | ⟨hle, _, hlt, hd⟩)⟩
        · exact ⟨by omega, by omega, hd⟩
        · have : p ∣ k := by rw [← Nat.sub_add_cancel hle]; exact dvd_add hd hd0
          exact ⟨by omega, by omega, this⟩
      · rintro ⟨hk1, hk2, hd⟩
        refine ⟨by omega, ?_⟩
        by_cases hlt : k < p * 2 ^ r
        · exact Or.inl ⟨hk1, hlt, hd⟩
        · have hle : p * 2 ^ r ≤ k := by omega
          exact Or.inr ⟨hle, by omega, by omega, Nat.dvd_sub hd hd0⟩

private lemma testBit_foldl_lor (f : ℕ → ℕ) (l : List ℕ) (acc k : ℕ) :
    (l.foldl (fun a x => a ||| f x) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ x ∈ l, (f x).testBit k = true := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨y, hy, hfy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · exact Or.inr ⟨y, Or.inr hy, hfy⟩
    · rintro (h | ⟨y, rfl | hy, hfy⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hfy)
      · exact Or.inr ⟨y, hy, hfy⟩

private lemma testBit_compMaskGen (L k : ℕ) (hL : L < 2 * 2 ^ 20) :
    (compMaskGen L).testBit k = true ↔ k ≤ L ∧ ∃ p ∈ smallPrimes1000, p * p ≤ k ∧ p ∣ k := by
  rw [compMaskGen, testBit_foldl_lor]
  have h0 : (0 : ℕ).testBit k = false := by simp
  simp only [h0, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨p, hp, htb⟩
    rw [Nat.testBit_mod_two_pow, testBit_mul_two_pow, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at htb
    rcases htb with ⟨hk1, hkpp, hmult⟩
    have hp2 : 2 ≤ p := h_sp_ge_2 p hp
    rw [testBit_multMaskPowGen L p 20 (k - p * p) (by omega), decide_eq_true_eq] at hmult
    have hd : p ∣ k := by
      have : p ∣ p * p := dvd_mul_right p p
      rw [← Nat.sub_add_cancel hkpp]
      exact dvd_add hmult.2.2 this
    exact ⟨by omega, p, hp, hkpp, hd⟩
  · rintro ⟨hk1, p, hp, hkpp, hd⟩
    refine ⟨p, hp, ?_⟩
    rw [Nat.testBit_mod_two_pow, testBit_mul_two_pow, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    have hp2 : 2 ≤ p := h_sp_ge_2 p hp
    refine ⟨by omega, hkpp, ?_⟩
    rw [testBit_multMaskPowGen L p 20 (k - p * p) (by omega), decide_eq_true_eq]
    have hksub : k - p * p ≤ L := by omega
    have hpow : 2 * 2 ^ 20 ≤ p * 2 ^ 20 := Nat.mul_le_mul_right (2 ^ 20) hp2
    have h20 : k - p * p < p * 2 ^ 20 := by
      have hkL : k ≤ L := hk1
      omega
    exact ⟨hksub, h20, Nat.dvd_sub hd (dvd_mul_right p p)⟩

private lemma testBit_allIcc3Gen (L k : ℕ) (hL : 2 ≤ L) :
    (allIcc3Gen L).testBit k = decide (3 ≤ k ∧ k ≤ L) := by
  rw [allIcc3Gen, testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private lemma testBit_primeMask (k : ℕ) :
    primeMask.testBit k = true ↔ k ∈ samplePrimes := by
  rw [primeMask, primeMaskGen, Nat.testBit_xor, Nat.testBit_land]
  have hiff : ((allIcc3Gen 1000000).testBit k ^^ ((allIcc3Gen 1000000).testBit k && (compMaskGen 1000000).testBit k)) = true ↔
      (allIcc3Gen 1000000).testBit k = true ∧ (compMaskGen 1000000).testBit k = false := by
    cases (allIcc3Gen 1000000).testBit k <;> cases (compMaskGen 1000000).testBit k <;> decide
  rw [hiff, testBit_allIcc3Gen 1000000 k (by norm_num), decide_eq_true_eq]
  simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hk3, hk6⟩, hcomp⟩
    refine ⟨⟨hk3, hk6⟩, ?_⟩
    by_contra hnp
    have hne1 : k ≠ 1 := by omega
    have hmf_p : Nat.Prime k.minFac := Nat.minFac_prime hne1
    have hmf_dvd : k.minFac ∣ k := Nat.minFac_dvd k
    have hmf_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : k.minFac < 1001 := by nlinarith
    have hmf_ge2 : 2 ≤ k.minFac := hmf_p.two_le
    have hmf_mem : k.minFac ∈ smallPrimes1000 := by
      by_contra hnot
      obtain ⟨q, hqmem, hqlt, hqdvd⟩ := h_comp_1000 k.minFac hmf_lt hmf_ge2 hnot
      have hq2 : 2 ≤ q := by
        rcases (by simpa using hqmem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rcases hmf_p.eq_one_or_self_of_dvd q hqdvd with h1 | h1 <;> omega
    have hct : (compMaskGen 1000000).testBit k = true :=
      (testBit_compMaskGen 1000000 k (by norm_num)).mpr ⟨hk6, k.minFac, hmf_mem, by nlinarith, hmf_dvd⟩
    rw [hct] at hcomp; cases hcomp
  · rintro ⟨⟨hk3, hk6⟩, hpk⟩
    refine ⟨⟨hk3, hk6⟩, ?_⟩
    by_contra hcomp
    have hct : (compMaskGen 1000000).testBit k = true := Bool.eq_true_of_not_eq_false hcomp
    obtain ⟨_, p, hpmem, hppsq, hpdvd⟩ := (testBit_compMaskGen 1000000 k (by norm_num)).mp hct
    have hp2 : 2 ≤ p := h_sp_ge_2 p hpmem
    have hplt : p < k := by nlinarith
    rcases hpk.eq_one_or_self_of_dvd p hpdvd with h1 | h1 <;> omega

private lemma testBit_add_mul_two_pow {A B s i : ℕ} (hA : A < 2 ^ s) :
    (A + B * 2 ^ s).testBit i = if i < s then A.testBit i else B.testBit (i - s) := by
  split_ifs with his
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hs : s = i + (s - i - 1 + 1) := by omega
    have hpow : B * 2 ^ s = (2 * (B * 2 ^ (s - i - 1))) * 2 ^ i := by
      conv_lhs => rw [hs, Nat.pow_add, Nat.pow_succ]
      ring
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.mul_comm 2 (B * 2 ^ (s - i - 1)),
      Nat.add_mul_mod_self_right]
  · have hsi : s ≤ i := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hi : i = s + (i - s) := by omega
    conv_lhs => rw [hi, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt hA, Nat.zero_add]

private lemma sum_radix_lt (M W : ℕ) (d : ℕ → ℕ) (hd : ∀ j < M, d j < 2 ^ W) :
    ∑ j ∈ Finset.range M, d j * 2 ^ (j * W) < 2 ^ (M * W) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, Nat.pow_add]
    have ih' := ih (fun j hj => hd j (Nat.lt_succ_of_lt hj))
    have hM := hd M (Nat.lt_succ_self M)
    nlinarith [Nat.two_pow_pos (M * W)]

private lemma testBit_radix_sum (M W : ℕ) (hW : 0 < W) (d : ℕ → ℕ)
    (hd : ∀ j < M, d j < 2 ^ W) (i : ℕ) :
    (∑ j ∈ Finset.range M, d j * 2 ^ (j * W)).testBit i =
      (decide (i / W < M) && (d (i / W)).testBit (i % W)) := by
  induction M generalizing i with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hlt := sum_radix_lt M W d (fun j hj => hd j (Nat.lt_succ_of_lt hj))
    rw [testBit_add_mul_two_pow hlt]
    split_ifs with his
    · have hdiv : i / W < M := (Nat.div_lt_iff_lt_mul hW).mpr (by simpa [Nat.mul_comm] using his)
      have hdiv1 : i / W < M + 1 := Nat.lt_succ_of_lt hdiv
      rw [ih (fun j hj => hd j (Nat.lt_succ_of_lt hj)) i]
      simp [hdiv, hdiv1]
    · have hge : M ≤ i / W := by
        rw [Nat.le_div_iff_mul_le hW]
        omega
      by_cases hlt1 : i / W < M + 1
      · have hq : i / W = M := by omega
        have hrem : i - M * W = i % W := by
          have := Nat.div_add_mod i W
          rw [hq, Nat.mul_comm W M] at this
          omega
        simp [hq, hrem]
      · have hge1 : W ≤ i - M * W := by
          have h1 : M + 1 ≤ i / W := by omega
          have h2 : (M + 1) * W ≤ i := by
            simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hW).mp h1
          rw [Nat.succ_mul] at h2
          omega
        have hfalse := testBit_lt_two_pow (hd M (Nat.lt_succ_self M)) hge1
        simp [hlt1, hfalse]

private lemma testBit_repBlocks (period r x i : ℕ) (hp : 0 < period) (hx : x < 2 ^ period) :
    (repBlocks period r x).testBit i =
      (decide (i / period < 2 ^ r) && x.testBit (i % period)) := by
  induction r generalizing i with
  | zero =>
    simp only [repBlocks, Nat.pow_zero]
    by_cases hi : i < period
    · have hdiv : i / period = 0 := Nat.div_eq_of_lt hi
      have hmod : i % period = i := Nat.mod_eq_of_lt hi
      simp [hdiv, hmod]
    · have hge : period ≤ i := by omega
      have hdiv : ¬ i / period < 1 := by
        intro h
        have h1 := (Nat.div_lt_iff_lt_mul hp).mp h
        omega
      have hfalse := testBit_lt_two_pow hx hge
      simp [hdiv, hfalse]
  | succ r ih =>
    simp only [repBlocks]
    rw [Nat.testBit_lor, ih i, testBit_mul_two_pow, ih]
    by_cases hi : i < period * 2 ^ r
    · have hdiv : i / period < 2 ^ r := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hi)
      have hdiv1 : i / period < 2 ^ (r + 1) :=
        lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
      have hnotle : ¬ period * 2 ^ r ≤ i := by omega
      simp [hdiv, hdiv1, hnotle]
    · have hle : period * 2 ^ r ≤ i := by omega
      have hnotlt : ¬ i / period < 2 ^ r := by
        have h1 : 2 ^ r ≤ i / period :=
          (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hle)
        omega
      have hsub_div : (i - period * 2 ^ r) / period = i / period - 2 ^ r :=
        Nat.sub_mul_div i period (2 ^ r)
      have hsub_mod : (i - period * 2 ^ r) % period = i % period :=
        Nat.sub_mul_mod hle
      simp only [hnotlt, decide_false, Bool.false_and, Bool.false_or, hle, decide_true, Bool.true_and,
        hsub_div, hsub_mod]
      congr 2
      rw [Nat.pow_succ]
      apply propext
      omega

private lemma testBit_swarMask (k i : ℕ) (hk : k ≤ 19) :
    (swarMask k).testBit i = (decide (i < 2 ^ 20) && decide ((i / 2 ^ k) % 2 = 0)) := by
  rw [swarMask, testBit_repBlocks (2 ^ (k + 1)) (19 - k) (2 ^ (2 ^ k) - 1) i (Nat.two_pow_pos (k + 1))]
  · rw [Nat.testBit_two_pow_sub_one]
    have hpow : 2 ^ (k + 1) * 2 ^ (19 - k) = 2 ^ 20 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt1 : i / 2 ^ (k + 1) < 2 ^ (19 - k) ↔ i < 2 ^ 20 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k + 1)), Nat.mul_comm, hpow]
    have hlt2 : i % 2 ^ (k + 1) < 2 ^ k ↔ (i / 2 ^ k) % 2 = 0 := by
      have hw : 0 < 2 ^ k := Nat.two_pow_pos k
      have hdm := Nat.div_add_mod i (2 ^ k)
      have hq := Nat.div_add_mod (i / 2 ^ k) 2
      have h2k : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      have hrem : i % (2 ^ k * 2) = 2 ^ k * ((i / 2 ^ k) % 2) + i % 2 ^ k := by
        have hmod := Nat.mod_lt i hw
        have hmod2 : (i / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hlt_prod : 2 ^ k * ((i / 2 ^ k) % 2) + i % 2 ^ k < 2 ^ k * 2 := by nlinarith
        have hdecomp : i = 2 ^ k * 2 * (i / 2 ^ k / 2) + (2 ^ k * ((i / 2 ^ k) % 2) + i % 2 ^ k) := by
          zify
          have hdmZ : (2 ^ k : ℤ) * (i / 2 ^ k) + i % 2 ^ k = i := by exact_mod_cast hdm
          have hqZ : (2 : ℤ) * (i / 2 ^ k / 2) + (i / 2 ^ k) % 2 = i / 2 ^ k := by exact_mod_cast hq
          linear_combination -hdmZ - (2 ^ k : ℤ) * hqZ
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt_prod]
      rw [h2k, hrem]
      have hmodlt : i % 2 ^ k < 2 ^ k := Nat.mod_lt i hw
      have hmod2 : (i / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      constructor
      · intro h
        by_contra hne
        have h1 : (i / 2 ^ k) % 2 = 1 := by omega
        rw [h1] at h; omega
      · intro h0
        rw [h0]; omega
    simp [hlt1, hlt2]
  · have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
      (Nat.pow_le_pow_right (by norm_num) hle)

private lemma swar_mask_even (k : ℕ) (hk : k ≤ 19) (d : ℕ → ℕ)
    (hd : ∀ j < 2 ^ (20 - k), d j < 2 ^ (2 ^ k)) :
    (∑ j ∈ Finset.range (2 ^ (20 - k)), d j * 2 ^ (j * 2 ^ k)) &&& swarMask k =
      ∑ m ∈ Finset.range (2 ^ (19 - k)), d (2 * m) * 2 ^ (m * 2 ^ (k + 1)) := by
  have hM : 2 ^ (20 - k) = 2 * 2 ^ (19 - k) := by
    have : 20 - k = (19 - k) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hd_even : ∀ m < 2 ^ (19 - k), d (2 * m) < 2 ^ (2 ^ (k + 1)) := by
    intro m hm
    refine lt_of_lt_of_le (hd (2 * m) (by rw [hM]; omega)) ?_
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, testBit_radix_sum _ (2 ^ k) (Nat.two_pow_pos k) d hd i,
    testBit_swarMask k i hk,
    testBit_radix_sum _ (2 ^ (k + 1)) (Nat.two_pow_pos (k + 1)) (fun m => d (2 * m)) hd_even i]
  have hwpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow : 2 ^ k * 2 ^ (20 - k) = 2 ^ 20 := by rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (k + 1) * 2 ^ (19 - k) = 2 ^ 20 := by rw [← Nat.pow_add]; congr 1; omega
  by_cases hi20 : i < 2 ^ 20
  · have hdiv1 : i / 2 ^ k < 2 ^ (20 - k) :=
      (Nat.div_lt_iff_lt_mul hwpos).mpr (by simpa [Nat.mul_comm] using by linarith)
    have hdiv2 : i / 2 ^ (k + 1) < 2 ^ (19 - k) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by simpa [Nat.mul_comm] using by linarith)
    simp only [hi20, decide_true, hdiv1, hdiv2, Bool.true_and]
    by_cases heven : (i / 2 ^ k) % 2 = 0
    · have hq : i / 2 ^ k = 2 * (i / 2 ^ (k + 1)) := by
        rw [h2k, Nat.mul_comm 2 (2 ^ k), ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (i / 2 ^ k) 2
        omega
      have hrem : i % 2 ^ (k + 1) = i % 2 ^ k := by
        have hdm1 := Nat.div_add_mod i (2 ^ k)
        have hdm2 := Nat.div_add_mod i (2 ^ (k + 1))
        have h2k_mul : 2 ^ (k + 1) * (i / 2 ^ (k + 1)) = 2 ^ k * (i / 2 ^ k) := by
          rw [hq, h2k]; ring
        omega
      simp [hq, hrem]
    · have hge : 2 ^ k ≤ i % 2 ^ (k + 1) := by
        have hdm1 := Nat.div_add_mod i (2 ^ k)
        have hdm2 := Nat.div_add_mod i (2 ^ (k + 1))
        have hq : i / 2 ^ (k + 1) = (i / 2 ^ k) / 2 := by
          rw [h2k, Nat.mul_comm 2 (2 ^ k), Nat.div_div_eq_div_mul]
        have h2 : i / 2 ^ k = 2 * (i / 2 ^ (k + 1)) + 1 := by
          have := Nat.div_add_mod (i / 2 ^ k) 2
          omega
        have hmul_eq : 2 ^ (k + 1) * (i / 2 ^ (k + 1)) + 2 ^ k = 2 ^ k * (i / 2 ^ k) := by
          rw [h2, h2k]; ring
        have hmodlt : i % 2 ^ k < 2 ^ k := Nat.mod_lt i hwpos
        omega
      have hd_lt : d (2 * (i / 2 ^ (k + 1))) < 2 ^ (2 ^ k) :=
        hd _ (by rw [hM]; exact Nat.mul_lt_mul_of_pos_left hdiv2 (by norm_num))
      have hfalse := testBit_lt_two_pow hd_lt hge
      simp [heven, hfalse]
  · have hnot1 : ¬ i / 2 ^ k < 2 ^ (20 - k) := by
      rw [Nat.div_lt_iff_lt_mul hwpos, Nat.mul_comm, hpow]; exact hi20
    have hnot2 : ¬ i / 2 ^ (k + 1) < 2 ^ (19 - k) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hpow2]; exact hi20
    simp [hnot1, hnot2]

private lemma swar_div_mask_odd (k : ℕ) (hk : k ≤ 19) (d : ℕ → ℕ)
    (hd : ∀ j < 2 ^ (20 - k), d j < 2 ^ (2 ^ k)) :
    ((∑ j ∈ Finset.range (2 ^ (20 - k)), d j * 2 ^ (j * 2 ^ k)) / 2 ^ (2 ^ k)) &&& swarMask k =
      ∑ m ∈ Finset.range (2 ^ (19 - k)), d (2 * m + 1) * 2 ^ (m * 2 ^ (k + 1)) := by
  have hM : 2 ^ (20 - k) = 2 * 2 ^ (19 - k) := by
    have : 20 - k = (19 - k) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hd_odd : ∀ m < 2 ^ (19 - k), d (2 * m + 1) < 2 ^ (2 ^ (k + 1)) := by
    intro m hm
    refine lt_of_lt_of_le (hd (2 * m + 1) (by rw [hM]; omega)) ?_
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.testBit_div_two_pow,
    testBit_radix_sum _ (2 ^ k) (Nat.two_pow_pos k) d hd (i + 2 ^ k),
    testBit_swarMask k i hk,
    testBit_radix_sum _ (2 ^ (k + 1)) (Nat.two_pow_pos (k + 1)) (fun m => d (2 * m + 1)) hd_odd i]
  have hwpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow : 2 ^ k * 2 ^ (20 - k) = 2 ^ 20 := by rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (k + 1) * 2 ^ (19 - k) = 2 ^ 20 := by rw [← Nat.pow_add]; congr 1; omega
  by_cases hi20 : i < 2 ^ 20
  · have hdiv2 : i / 2 ^ (k + 1) < 2 ^ (19 - k) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by simpa [Nat.mul_comm] using by linarith)
    simp only [hi20, decide_true, hdiv2, Bool.true_and]
    by_cases heven : (i / 2 ^ k) % 2 = 0
    · have hq : i / 2 ^ k = 2 * (i / 2 ^ (k + 1)) := by
        rw [h2k, Nat.mul_comm 2 (2 ^ k), ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (i / 2 ^ k) 2
        omega
      have hdiv_add : (i + 2 ^ k) / 2 ^ k = 2 * (i / 2 ^ (k + 1)) + 1 := by
        rw [Nat.add_div_right _ hwpos, hq]
      have hlt_m : 2 * (i / 2 ^ (k + 1)) + 1 < 2 ^ (20 - k) := by
        rw [hM]; omega
      have hmod_add : (i + 2 ^ k) % 2 ^ k = i % 2 ^ k := Nat.add_mod_right i (2 ^ k)
      have hrem : i % 2 ^ (k + 1) = i % 2 ^ k := by
        have hdm1 := Nat.div_add_mod i (2 ^ k)
        have hdm2 := Nat.div_add_mod i (2 ^ (k + 1))
        have h2k_mul : 2 ^ (k + 1) * (i / 2 ^ (k + 1)) = 2 ^ k * (i / 2 ^ k) := by
          rw [hq, h2k]; ring
        omega
      simp [heven, hdiv_add, hlt_m, hmod_add, hrem]
    · have hge : 2 ^ k ≤ i % 2 ^ (k + 1) := by
        have hdm1 := Nat.div_add_mod i (2 ^ k)
        have hdm2 := Nat.div_add_mod i (2 ^ (k + 1))
        have hq : i / 2 ^ (k + 1) = (i / 2 ^ k) / 2 := by
          rw [h2k, Nat.mul_comm 2 (2 ^ k), Nat.div_div_eq_div_mul]
        have h2 : i / 2 ^ k = 2 * (i / 2 ^ (k + 1)) + 1 := by
          have := Nat.div_add_mod (i / 2 ^ k) 2
          omega
        have hmul_eq : 2 ^ (k + 1) * (i / 2 ^ (k + 1)) + 2 ^ k = 2 ^ k * (i / 2 ^ k) := by
          rw [h2, h2k]; ring
        have hmodlt : i % 2 ^ k < 2 ^ k := Nat.mod_lt i hwpos
        omega
      have hd_lt : d (2 * (i / 2 ^ (k + 1)) + 1) < 2 ^ (2 ^ k) :=
        hd _ (by rw [hM]; omega)
      have hfalse := testBit_lt_two_pow hd_lt hge
      simp [heven, hfalse]
  · have hge20 : 2 ^ 20 ≤ i := by omega
    have hnot1 : ¬ i / 2 ^ k + 1 < 2 ^ (20 - k) := by
      have hdiv20 : 2 ^ (20 - k) ≤ i / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le hwpos, Nat.mul_comm, hpow]; exact hge20
      omega
    have hnot2 : ¬ i / 2 ^ (k + 1) < 2 ^ (19 - k) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hpow2]; exact hi20
    rw [Nat.add_div_right i hwpos]
    simp [hnot1, hnot2]

private noncomputable def blockPrimes (k j : ℕ) : Finset ℕ :=
  samplePrimes.filter (fun p => j * 2 ^ k ≤ p ∧ p < (j + 1) * 2 ^ k)

private noncomputable def blockCnt (k j : ℕ) : ℕ :=
  (blockPrimes k j).card

private noncomputable def blockSum (k j : ℕ) : ℕ :=
  ∑ p ∈ blockPrimes k j, (p - j * 2 ^ k)

private lemma mul_pred_lt_two_pow (n : ℕ) : n * (n - 1) < 2 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | _ | _ | n
    · simp
    · norm_num
    · norm_num
    · have hih : (n + 3) * (n + 2) < 2 * 2 ^ (n + 3) := by simpa using ih
      have hmul : (n + 4) * (n + 3) ≤ 2 * ((n + 3) * (n + 2)) := by nlinarith
      have hpow : 2 * 2 ^ (n + 4) = 2 * (2 * 2 ^ (n + 3)) := by rw [Nat.pow_succ]; ring
      change (n + 4) * (n + 3) < 2 * 2 ^ (n + 4)
      rw [hpow]
      exact lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_left hih (by norm_num))

private lemma blockCnt_lt (k j : ℕ) : blockCnt k j < 2 ^ (2 ^ k) := by
  have hsub : blockPrimes k j ⊆ Finset.Ico (j * 2 ^ k) ((j + 1) * 2 ^ k) := by
    intro p hp
    simp only [blockPrimes, Finset.mem_filter] at hp
    simp [Finset.mem_Ico, hp.2]
  have hcard : blockCnt k j ≤ 2 ^ k := by
    have hc := Finset.card_le_card hsub
    change blockCnt k j ≤ (Finset.Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).card at hc
    rw [Nat.card_Ico] at hc
    have hdiff : (j + 1) * 2 ^ k - j * 2 ^ k = 2 ^ k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    omega
  exact lt_of_le_of_lt hcard Nat.lt_two_pow_self

private lemma blockSum_lt (k j : ℕ) : blockSum k j < 2 ^ (2 ^ k) := by
  have hsub : blockPrimes k j ⊆ Finset.Ico (j * 2 ^ k) ((j + 1) * 2 ^ k) := by
    intro p hp
    simp only [blockPrimes, Finset.mem_filter] at hp
    simp [Finset.mem_Ico, hp.2]
  have hsum : blockSum k j ≤ ∑ p ∈ Finset.Ico (j * 2 ^ k) ((j + 1) * 2 ^ k), (p - j * 2 ^ k) :=
    Finset.sum_le_sum_of_subset hsub
  have hico : ∑ p ∈ Finset.Ico (j * 2 ^ k) ((j + 1) * 2 ^ k), (p - j * 2 ^ k) =
      ∑ t ∈ Finset.range (2 ^ k), t := by
    have hadd := Finset.sum_Ico_add (fun p => p - j * 2 ^ k) 0 (2 ^ k) (j * 2 ^ k)
    simp only [Nat.zero_add, Nat.add_sub_cancel_left] at hadd
    have hhi : (j + 1) * 2 ^ k = 2 ^ k + j * 2 ^ k := by ring
    rw [hhi, ← hadd, Nat.Ico_zero_eq_range]
  have h2sum : 2 * (∑ t ∈ Finset.range (2 ^ k), t) = 2 ^ k * (2 ^ k - 1) := by
    have := Finset.sum_range_id_mul_two (2 ^ k)
    omega
  have hlt := mul_pred_lt_two_pow (2 ^ k)
  omega

private lemma blockPrimes_split (k m : ℕ) :
    blockPrimes (k + 1) m = blockPrimes k (2 * m) ∪ blockPrimes k (2 * m + 1) := by
  unfold blockPrimes
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · rintro ⟨hp, h1, h2⟩
    rw [hpow] at h1 h2
    by_cases hmid : p < (2 * m + 1) * 2 ^ k
    · left; exact ⟨hp, by nlinarith, hmid⟩
    · right; exact ⟨hp, by omega, by nlinarith⟩
  · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩) <;> rw [hpow] <;> exact ⟨hp, by nlinarith, by nlinarith⟩

private lemma blockPrimes_disj (k m : ℕ) :
    Disjoint (blockPrimes k (2 * m)) (blockPrimes k (2 * m + 1)) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [blockPrimes, Finset.mem_filter] at hp1 hp2
  omega

private lemma blockCnt_succ (k m : ℕ) :
    blockCnt (k + 1) m = blockCnt k (2 * m) + blockCnt k (2 * m + 1) := by
  rw [blockCnt, blockPrimes_split, Finset.card_union_of_disjoint (blockPrimes_disj k m)]
  rfl

private lemma blockSum_succ (k m : ℕ) :
    blockSum (k + 1) m = blockSum k (2 * m) + blockSum k (2 * m + 1) + blockCnt k (2 * m + 1) * 2 ^ k := by
  rw [blockSum, blockPrimes_split, Finset.sum_union (blockPrimes_disj k m)]
  have hL : ∑ p ∈ blockPrimes k (2 * m), (p - m * 2 ^ (k + 1)) = blockSum k (2 * m) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have : m * 2 ^ (k + 1) = (2 * m) * 2 ^ k := by rw [Nat.pow_succ]; ring
    rw [this]
  have hR : ∑ p ∈ blockPrimes k (2 * m + 1), (p - m * 2 ^ (k + 1)) =
      blockSum k (2 * m + 1) + blockCnt k (2 * m + 1) * 2 ^ k := by
    have hcongr : ∑ p ∈ blockPrimes k (2 * m + 1), (p - m * 2 ^ (k + 1)) =
        ∑ p ∈ blockPrimes k (2 * m + 1), ((p - (2 * m + 1) * 2 ^ k) + 2 ^ k) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      simp only [blockPrimes, Finset.mem_filter] at hp
      have h1 : m * 2 ^ (k + 1) = (2 * m) * 2 ^ k := by rw [Nat.pow_succ]; ring
      have h2 : (2 * m + 1) * 2 ^ k = (2 * m) * 2 ^ k + 2 ^ k := by ring
      set X := (2 * m) * 2 ^ k
      set Y := 2 ^ k
      have hle : X + Y ≤ p := by rw [← h2]; exact hp.2.1
      rw [h1, h2]
      change p - X = p - (X + Y) + Y
      symm
      apply Nat.eq_sub_of_add_eq
      rw [Nat.add_assoc, Nat.add_comm Y X, Nat.sub_add_cancel hle]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rfl
  rw [hL, hR]
  omega

private lemma swarAll_spec (k : ℕ) (hk : k ≤ 20) :
    (swarAll k).1 = ∑ j ∈ Finset.range (2 ^ (20 - k)), blockCnt k j * 2 ^ (j * 2 ^ k) ∧
    (swarAll k).2 = ∑ j ∈ Finset.range (2 ^ (20 - k)), blockSum k j * 2 ^ (j * 2 ^ k) := by
  induction k with
  | zero =>
    simp only [swarAll, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      have htrs := testBit_radix_sum (2 ^ 20) 1 (by norm_num) (blockCnt 0) (fun j _ => blockCnt_lt 0 j) i
      simp only [Nat.div_one, Nat.mod_one] at htrs
      have hsum_eq : (∑ j ∈ Finset.range (2 ^ 20), blockCnt 0 j * 2 ^ j) =
          ∑ j ∈ Finset.range (2 ^ 20), blockCnt 0 j * 2 ^ (j * 1) := by
        refine Finset.sum_congr rfl (fun j _ => by simp)
      rw [← hsum_eq] at htrs
      rw [htrs]
      by_cases hi : i < 2 ^ 20
      · simp only [hi, decide_true, Bool.true_and]
        have hbp : blockPrimes 0 i = if i ∈ samplePrimes then {i} else ∅ := by
          ext p
          simp only [blockPrimes, Finset.mem_filter, Nat.pow_zero, Nat.mul_one]
          split_ifs with him
          · simp only [Finset.mem_singleton]; constructor
            · rintro ⟨_, h1, h2⟩; omega
            · rintro rfl; exact ⟨him, le_rfl, Nat.lt_succ_self _⟩
          · simp only [Finset.notMem_empty, iff_false, not_and]
            intro hp h1 h2
            have : p = i := by omega
            subst this; exact him hp
        by_cases him : i ∈ samplePrimes
        · have hpt : primeMask.testBit i = true := (testBit_primeMask i).mpr him
          have hbc : blockCnt 0 i = 1 := by simp [blockCnt, hbp, him]
          rw [hpt, hbc]; decide
        · have hpf : primeMask.testBit i = false := by
            cases h : primeMask.testBit i
            · rfl
            · exact False.elim (him ((testBit_primeMask i).mp h))
          have hbc : blockCnt 0 i = 0 := by simp [blockCnt, hbp, him]
          rw [hpf, hbc]; decide
      · have hpf : primeMask.testBit i = false := by
          cases h : primeMask.testBit i
          · rfl
          · have hm := (testBit_primeMask i).mp h
            simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc] at hm
            omega
        have hdec : decide (i < 2 ^ 20) = false := decide_eq_false hi
        rw [hdec, Bool.false_and, hpf]
    · symm
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hbs : blockSum 0 j = 0 := by
        rw [blockSum]
        refine Finset.sum_eq_zero (fun p hp => ?_)
        simp only [blockPrimes, Finset.mem_filter, Nat.pow_zero, Nat.mul_one] at hp
        omega
      rw [hbs, Nat.zero_mul]
  | succ k ih =>
    have hk19 : k ≤ 19 := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    simp only [swarAll, swarStep]
    have hcL := swar_mask_even k hk19 (blockCnt k) (fun j _ => blockCnt_lt k j)
    have hcR := swar_div_mask_odd k hk19 (blockCnt k) (fun j _ => blockCnt_lt k j)
    have hsL := swar_mask_even k hk19 (blockSum k) (fun j _ => blockSum_lt k j)
    have hsR := swar_div_mask_odd k hk19 (blockSum k) (fun j _ => blockSum_lt k j)
    rw [← ih1] at hcL hcR
    rw [← ih2] at hsL hsR
    have hM : 20 - (k + 1) = 19 - k := by omega
    rw [hM]
    constructor
    · rw [hcL, hcR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Nat.add_mul, blockCnt_succ]
    · rw [hsL, hsR, hcR, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Nat.mul_right_comm, ← Nat.add_mul, ← Nat.add_mul, blockSum_succ]

private lemma lane_eq_block (k j₀ : ℕ) (hk : k ≤ 20) (hj : j₀ < 2 ^ (20 - k)) :
    lane k (swarAll k).1 j₀ = blockCnt k j₀ ∧ lane k (swarAll k).2 j₀ = blockSum k j₀ := by
  obtain ⟨h1, h2⟩ := swarAll_spec k hk
  have hgen : ∀ (d : ℕ → ℕ) (hd : ∀ j < 2 ^ (20 - k), d j < 2 ^ (2 ^ k)),
      lane k (∑ j ∈ Finset.range (2 ^ (20 - k)), d j * 2 ^ (j * 2 ^ k)) j₀ = d j₀ := by
    intro d hd
    rw [lane]
    set M := 2 ^ (20 - k)
    set W := 2 ^ k
    have hsplit : Finset.range M = Finset.range j₀ ∪ Finset.Ico j₀ M := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range j₀) (Finset.Ico j₀ M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have hico : Finset.Ico j₀ M = insert j₀ (Finset.Ico (j₀ + 1) M) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnmem : j₀ ∉ Finset.Ico (j₀ + 1) M := by simp
    have hsum : ∑ j ∈ Finset.range M, d j * 2 ^ (j * W) =
        (∑ j ∈ Finset.range j₀, d j * 2 ^ (j * W)) +
        (d j₀ + (∑ j ∈ Finset.Ico (j₀ + 1) M, d j * 2 ^ ((j - (j₀ + 1)) * W)) * 2 ^ W) * 2 ^ (j₀ * W) := by
      rw [hsplit, Finset.sum_union hdisj, hico, Finset.sum_insert hnmem, Nat.add_mul]
      congr 1; congr 1
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j hj' => ?_)
      simp only [Finset.mem_Ico] at hj'
      have hexp : j * W = ((j - (j₀ + 1)) * W + W) + j₀ * W := by
        have h1' : (j - (j₀ + 1)) * W + W = (j - j₀) * W := by
          have : j - (j₀ + 1) + 1 = j - j₀ := by omega
          nlinarith
        have h2' : (j - j₀) * W + j₀ * W = j * W := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [mul_assoc, mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc, ← hexp]
    have hltL : ∑ j ∈ Finset.range j₀, d j * 2 ^ (j * W) < 2 ^ (j₀ * W) :=
      sum_radix_lt j₀ W d (fun j hjj => hd j (lt_trans hjj hj))
    rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hltL,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd j₀ hj)]
  rw [h1, h2]
  exact ⟨hgen (blockCnt k) (fun j _ => blockCnt_lt k j), hgen (blockSum k) (fun j _ => blockSum_lt k j)⟩

private lemma samplePrimes_card_eq : samplePrimes.card = 78497 := by
  have hlane := (lane_eq_block 20 0 (by norm_num) (by norm_num)).1
  have hbp : blockPrimes 20 0 = samplePrimes := by
    ext p
    simp only [blockPrimes, Finset.mem_filter, zero_mul, zero_add, one_mul]
    constructor
    · intro h; exact h.1
    · intro hp
      have hle : p ≤ 10 ^ 6 := by simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc] at hp; exact hp.1.2
      exact ⟨hp, Nat.zero_le _, by omega⟩
  rw [blockCnt, hbp] at hlane
  have hlt : 78497 < 2 ^ (2 ^ 20) :=
    lt_of_lt_of_le (by norm_num : 78497 < 2 ^ 17)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num : 17 ≤ 2 ^ 20))
  have hlane0 : lane 20 (swarAll 20).1 0 = (swarAll 20).1 := by
    rw [lane, zero_mul, Nat.pow_zero, Nat.div_one, h_swar_20, Nat.mod_eq_of_lt hlt]
  rw [← hlane, hlane0]
  exact h_swar_20

-- ============================================================
-- Module 2: Exact Sum of primeCounting p + 1
-- ============================================================

private lemma primeCounting_eq_card_filter (n : ℕ) :
    Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma sum_primeCounting_add_one :
    ∑ p ∈ samplePrimes, ((Nat.primeCounting p : ℝ) + 1) = (3081085747 : ℝ) := by
  set k := samplePrimes.card
  let e : Fin k ≃o samplePrimes := samplePrimes.orderIsoOfFin rfl
  have hbij : ∑ p ∈ samplePrimes, (Nat.primeCounting p + 1) =
      ∑ i : Fin k, (Nat.primeCounting (e i).1 + 1) := by
    rw [← Finset.sum_coe_sort samplePrimes]
    exact (Equiv.sum_comp e.toEquiv (fun x : samplePrimes => Nat.primeCounting x.1 + 1)).symm
  have hterm : ∀ i : Fin k, Nat.primeCounting (e i).1 + 1 = i.1 + 3 := by
    intro i
    have hp : (e i).1 ∈ samplePrimes := (e i).2
    have hp3 : 3 ≤ (e i).1 := by simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc] at hp; exact hp.1.1
    rw [primeCounting_eq_card_filter]
    have hset : (Finset.range ((e i).1 + 1)).filter Nat.Prime =
        insert 2 (samplePrimes.filter (· ≤ (e i).1)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        samplePrimes, Finset.mem_Icc]
      constructor
      · rintro ⟨hqle, hqp⟩
        rcases eq_or_ne q 2 with rfl | hq2
        · left; rfl
        · right
          have hqge3 : 3 ≤ q := by have := hqp.two_le; omega
          have hp6 : (e i).1 ≤ 10 ^ 6 := by
            simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc] at hp; exact hp.1.2
          exact ⟨⟨⟨hqge3, by omega⟩, hqp⟩, by omega⟩
      · rintro (rfl | ⟨⟨⟨_, _⟩, hqp⟩, hqle⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨by omega, hqp⟩
    have hnmem2 : 2 ∉ samplePrimes.filter (· ≤ (e i).1) := by
      simp [samplePrimes]
    have hinj : Function.Injective (fun j : Fin k => (e j).1) := fun j₁ j₂ h =>
      e.injective (Subtype.ext h)
    have himg : samplePrimes.filter (· ≤ (e i).1) = (Finset.Iic i).image (fun j => (e j).1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
      constructor
      · rintro ⟨hx, hxle⟩
        refine ⟨e.symm ⟨x, hx⟩, ?_, ?_⟩
        · rw [← e.le_iff_le]
          rw [e.apply_symm_apply]
          exact hxle
        · rw [e.apply_symm_apply]
      · rintro ⟨j, hjle, rfl⟩
        exact ⟨(e j).2, e.le_iff_le.mpr hjle⟩
    rw [hset, Finset.card_insert_of_notMem hnmem2, himg,
      Finset.card_image_of_injective _ hinj, Fin.card_Iic]
  have hsum_nat : 2 * (∑ p ∈ samplePrimes, (Nat.primeCounting p + 1)) = k * (k + 5) := by
    rw [hbij]
    have hcongr : ∑ i : Fin k, (Nat.primeCounting (e i).1 + 1) = ∑ i : Fin k, (i.1 + 3) :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun n => n + 3)]
    clear hbij hterm hcongr e
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      ring
  have hsum_exact : ∑ p ∈ samplePrimes, (Nat.primeCounting p + 1) = 3081085747 := by
    have hk : k = 78497 := samplePrimes_card_eq
    rw [hk] at hsum_nat
    omega
  have hcast : (∑ p ∈ samplePrimes, ((Nat.primeCounting p : ℝ) + 1)) =
      ((∑ p ∈ samplePrimes, (Nat.primeCounting p + 1) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hsum_exact]
  norm_num

-- ============================================================
-- Module 4: artanh Real.log Bounds & Concavity Tangent/Secant
-- ============================================================

private noncomputable def artanhPoly (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7)

private lemma hasDerivAt_artanhDiff (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)) - artanhPoly x) (2 * t ^ 8 / (1 - t ^ 2)) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 3 := ht.2
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have h1pt0 : 1 + t ≠ 0 := ne_of_gt h1pt
  have h1mt0 : 1 - t ≠ 0 := ne_of_gt h1mt
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hpos : (1 + t) / (1 - t) ≠ 0 := ne_of_gt (div_pos h1pt h1mt)
  have hd_quo : HasDerivAt (fun x => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t := by
    have h1 : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun x => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    exact (h1.div h2 h1mt0).congr_deriv (by ring)
  have hd_log : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
    exact (hd_quo.log hpos).congr_deriv (by field_simp; ring)
  have hd_poly : HasDerivAt artanhPoly (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := by
    unfold artanhPoly
    have h1 := hasDerivAt_id t
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have h5 := (hasDerivAt_pow 5 t).div_const 5
    have h7 := (hasDerivAt_pow 7 t).div_const 7
    exact ((((h1.add h3).add h5).add h7).const_mul 2).congr_deriv (by norm_num)
  exact (hd_log.sub hd_poly).congr_deriv (by field_simp; ring)

private lemma artanh_bounds (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    artanhPoly u ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ artanhPoly u + u ^ 9 / 4 := by
  let D := Set.Icc (0 : ℝ) (1 / 3)
  have hconv : Convex ℝ D := convex_Icc 0 (1 / 3)
  have hcont_log : ContinuousOn (fun x => Real.log ((1 + x) / (1 - x))) D := by
    refine ContinuousOn.log (ContinuousOn.div (continuous_const.add continuous_id).continuousOn
      (continuous_const.sub continuous_id).continuousOn ?_) ?_
    · intro x hx; exact ne_of_gt (by linarith [hx.2])
    · intro x hx; exact ne_of_gt (div_pos (by linarith [hx.1]) (by linarith [hx.2]))
  have hcont_poly : ContinuousOn artanhPoly D := by
    unfold artanhPoly; fun_prop
  have hg1_mono : MonotoneOn (fun x => Real.log ((1 + x) / (1 - x)) - artanhPoly x) D := by
    refine monotoneOn_of_deriv_nonneg hconv (hcont_log.sub hcont_poly) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_artanhDiff x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_artanhDiff x hx).deriv]
      exact div_nonneg (by positivity) (by nlinarith [hx.1, hx.2])
  have hg2_mono : MonotoneOn (fun x => artanhPoly x + x ^ 9 / 4 - Real.log ((1 + x) / (1 - x))) D := by
    have hd2 : ∀ x ∈ interior D, HasDerivAt
        (fun t => artanhPoly t + t ^ 9 / 4 - Real.log ((1 + t) / (1 - t)))
        (9 / 4 * x ^ 8 - 2 * x ^ 8 / (1 - x ^ 2)) x := by
      intro x hx
      rw [interior_Icc] at hx
      have hpt : 0 < x := hx.1
      have ht1 : x < 1 / 3 := hx.2
      have h1mt0 : 1 - x ≠ 0 := by linarith
      have hpos : (1 + x) / (1 - x) ≠ 0 := ne_of_gt (div_pos (by linarith) (by linarith))
      have h1mt2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      have h1px : 1 + x ≠ 0 := by linarith
      have hd_quo : HasDerivAt (fun t => (1 + t) / (1 - t)) (2 / (1 - x) ^ 2) x :=
        (((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h1mt0).congr_deriv (by simp; ring)
      have hd_log : HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x :=
        (hd_quo.log hpos).congr_deriv (by field_simp; ring)
      have hd_poly : HasDerivAt artanhPoly (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6)) x := by
        unfold artanhPoly
        exact ((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).add
          ((hasDerivAt_pow 5 x).div_const 5)).add ((hasDerivAt_pow 7 x).div_const 7)).const_mul 2
          |>.congr_deriv (by norm_num)
      have hd9 : HasDerivAt (fun t : ℝ => t ^ 9 / 4) (9 / 4 * x ^ 8) x :=
        ((hasDerivAt_pow 9 x).div_const 4).congr_deriv (by norm_num; ring)
      exact ((hd_poly.add hd9).sub hd_log).congr_deriv (by
        have hdiff : 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6) - 2 / (1 - x ^ 2) = -(2 * x ^ 8 / (1 - x ^ 2)) := by
          have h1mt2 : 1 - x ^ 2 ≠ 0 := by nlinarith
          field_simp; ring
        linarith)
    refine monotoneOn_of_deriv_nonneg hconv ((hcont_poly.add (by fun_prop)).sub hcont_log) ?_ ?_
    · intro x hx
      exact (hd2 x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd2 x hx).deriv]
      rw [interior_Icc] at hx
      have hden : 8 / 9 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hnum : 2 * x ^ 8 / (1 - x ^ 2) ≤ 9 / 4 * x ^ 8 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg (le_of_lt hx.1) 8]
      linarith
  have h0D : (0 : ℝ) ∈ D := ⟨le_rfl, by norm_num⟩
  have hv1 := hg1_mono h0D hu hu.1
  have hv2 := hg2_mono h0D hu hu.1
  have hval0 : artanhPoly 0 = 0 := by unfold artanhPoly; norm_num
  simp only [hval0, add_zero, sub_zero, div_one, Real.log_one, zero_pow (by norm_num : 9 ≠ 0),
    zero_div] at hv1 hv2
  constructor <;> linarith

private lemma checkLogLo_sound (num den e L : ℕ) (h : checkLogLo num den e L = true) :
    (L : ℝ) / 10 ^ 8 ≤ Real.log ((num : ℝ) / den) := by
  simp only [checkLogLo, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hden, hlo, hhi⟩, hineq⟩
  have hdenR : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have h2eR : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hnum_ge : (den : ℝ) * 2 ^ e ≤ num := by exact_mod_cast hlo
  have hnum_le : (num : ℝ) ≤ 2 * den * 2 ^ e := by exact_mod_cast hhi
  set y : ℝ := (num : ℝ) / (den * 2 ^ e)
  have hy1 : 1 ≤ y := (one_le_div (mul_pos hdenR h2eR)).mpr hnum_ge
  have hy2 : y ≤ 2 := (div_le_iff₀ (mul_pos hdenR h2eR)).mpr (by linarith)
  set p_u : ℕ := num - den * 2 ^ e
  set q_u : ℕ := num + den * 2 ^ e
  set u : ℝ := (p_u : ℝ) / (q_u : ℝ)
  have hpu : (p_u : ℝ) = (num : ℝ) - den * 2 ^ e := by
    dsimp [p_u]; rw [Nat.cast_sub hlo]; push_cast; rfl
  have hqu : (q_u : ℝ) = (num : ℝ) + den * 2 ^ e := by
    dsimp [q_u]; push_cast; rfl
  have hqu_pos : (0 : ℝ) < q_u := by rw [hqu]; positivity
  have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 3) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hqu_pos), ?_⟩
    rw [div_le_div_iff₀ hqu_pos (by norm_num : (0 : ℝ) < 3), hpu, hqu]
    linarith
  have hu_eq : u = (y - 1) / (y + 1) := by
    dsimp [u, y]; rw [hpu, hqu]
    have h1 : (den : ℝ) * 2 ^ e ≠ 0 := ne_of_gt (mul_pos hdenR h2eR)
    have h2 : (num : ℝ) / ((den : ℝ) * 2 ^ e) + 1 ≠ 0 := by
      have : 1 ≤ (num : ℝ) / ((den : ℝ) * 2 ^ e) := hy1
      linarith
    field_simp
  have hy_eq : (1 + u) / (1 - u) = y := by
    rw [hu_eq]
    have hy1_pos : y + 1 ≠ 0 := by linarith
    field_simp; ring
  have hlog_y := (artanh_bounds u hu_mem).1
  rw [hy_eq] at hlog_y
  have hlog_eq : Real.log ((num : ℝ) / den) = (e : ℝ) * Real.log 2 + Real.log y := by
    have hpos_arg : (num : ℝ) / den = 2 ^ e * y := by
      dsimp [y]; field_simp
    rw [hpos_arg, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  set P_num : ℕ := 2 * (105 * p_u * q_u^6 + 35 * p_u^3 * q_u^4 + 21 * p_u^5 * q_u^2 + 15 * p_u^7)
  set P_den : ℕ := 105 * q_u^7
  have hP_eq : artanhPoly u = (P_num : ℝ) / (P_den : ℝ) := by
    unfold artanhPoly
    dsimp [P_num, P_den, u]
    push_cast
    field_simp; ring
  have hineqR : (100 : ℝ) * L * (P_den : ℝ) ≤ (e : ℝ) * 6931471803 * (P_den : ℝ) + 10^10 * (P_num : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hineq
    push_cast at hcast
    linarith [hcast]
  have hPden_pos : (0 : ℝ) < (P_den : ℝ) := by dsimp [P_den]; push_cast; positivity
  have hlog2 := Real.log_two_gt_d9
  rw [hlog_eq]
  have hcomb : (L : ℝ) / 10 ^ 8 ≤ (e : ℝ) * (6931471803 / 10 ^ 10) + artanhPoly u := by
    rw [hP_eq, mul_div_assoc', div_add_div _ _ (by positivity) (ne_of_gt hPden_pos),
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he_nn : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  nlinarith

private lemma checkLogHi_sound (num den e U : ℕ) (h : checkLogHi num den e U = true) :
    Real.log ((num : ℝ) / den) ≤ (U : ℝ) / 10 ^ 8 := by
  simp only [checkLogHi, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hden, hlo, hhi⟩, hineq⟩
  have hdenR : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have h2eR : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hnum_ge : (den : ℝ) * 2 ^ e ≤ num := by exact_mod_cast hlo
  have hnum_le : (num : ℝ) ≤ 2 * den * 2 ^ e := by exact_mod_cast hhi
  set y : ℝ := (num : ℝ) / (den * 2 ^ e)
  have hy1 : 1 ≤ y := (one_le_div (mul_pos hdenR h2eR)).mpr hnum_ge
  have hy2 : y ≤ 2 := (div_le_iff₀ (mul_pos hdenR h2eR)).mpr (by linarith)
  set p_u : ℕ := num - den * 2 ^ e
  set q_u : ℕ := num + den * 2 ^ e
  set u : ℝ := (p_u : ℝ) / (q_u : ℝ)
  have hpu : (p_u : ℝ) = (num : ℝ) - den * 2 ^ e := by
    dsimp [p_u]; rw [Nat.cast_sub hlo]; push_cast; rfl
  have hqu : (q_u : ℝ) = (num : ℝ) + den * 2 ^ e := by
    dsimp [q_u]; push_cast; rfl
  have hqu_pos : (0 : ℝ) < q_u := by rw [hqu]; positivity
  have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 3) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hqu_pos), ?_⟩
    rw [div_le_div_iff₀ hqu_pos (by norm_num : (0 : ℝ) < 3), hpu, hqu]
    linarith
  have hu_eq : u = (y - 1) / (y + 1) := by
    dsimp [u, y]; rw [hpu, hqu]
    have h1 : (den : ℝ) * 2 ^ e ≠ 0 := ne_of_gt (mul_pos hdenR h2eR)
    have h2 : (num : ℝ) / ((den : ℝ) * 2 ^ e) + 1 ≠ 0 := by linarith
    field_simp
  have hy_eq : (1 + u) / (1 - u) = y := by
    rw [hu_eq]
    have hy1_pos : y + 1 ≠ 0 := by linarith
    field_simp; ring
  have hlog_y := (artanh_bounds u hu_mem).2
  rw [hy_eq] at hlog_y
  have hlog_eq : Real.log ((num : ℝ) / den) = (e : ℝ) * Real.log 2 + Real.log y := by
    have hpos_arg : (num : ℝ) / den = 2 ^ e * y := by
      dsimp [y]; field_simp
    rw [hpos_arg, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  set P_num : ℕ := 2 * (105 * p_u * q_u^6 + 35 * p_u^3 * q_u^4 + 21 * p_u^5 * q_u^2 + 15 * p_u^7)
  set R_num : ℕ := 4 * q_u^2 * P_num + 105 * p_u^9
  set R_den : ℕ := 420 * q_u^9
  have hR_eq : artanhPoly u + u ^ 9 / 4 = (R_num : ℝ) / (R_den : ℝ) := by
    unfold artanhPoly
    dsimp [R_num, R_den, P_num, u]
    push_cast
    field_simp; ring
  have hineqR : (e : ℝ) * 6931471808 * (R_den : ℝ) + 10^10 * (R_num : ℝ) ≤
      100 * (U : ℝ) * (R_den : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hineq
    push_cast at hcast
    linarith [hcast]
  have hRden_pos : (0 : ℝ) < (R_den : ℝ) := by dsimp [R_den]; push_cast; positivity
  have hlog2 := Real.log_two_lt_d9
  rw [hlog_eq]
  have hcomb : (e : ℝ) * (6931471808 / 10 ^ 10) + (artanhPoly u + u ^ 9 / 4) ≤ (U : ℝ) / 10 ^ 8 := by
    rw [hR_eq, mul_div_assoc', div_add_div _ _ (by positivity) (ne_of_gt hRden_pos),
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he_nn : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  nlinarith

private lemma log_three_gt_B_hi : (1.0850 : ℝ) < Real.log 3 := by
  have h2 := Real.log_two_gt_d9
  have hu : ((1 / 5 : ℝ)) ∈ Set.Icc (0 : ℝ) (1 / 3) := by norm_num
  have h32 := (artanh_bounds (1 / 5) hu).1
  have hratio : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  have hpoly : (2 / 5 : ℝ) ≤ artanhPoly (1 / 5) := by unfold artanhPoly; norm_num
  rw [hratio] at h32
  have hlog3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith

private noncomputable def fErr (B x : ℝ) : ℝ := x / (Real.log x - B)
private noncomputable def fErr' (B x : ℝ) : ℝ := (Real.log x - B - 1) / (Real.log x - B) ^ 2

private lemma two_le_log_sub {B x : ℝ} (hB : B ≤ 1.0850) (hx : 32 ≤ x) :
    2 ≤ Real.log x - B := by
  have h2 := Real.log_two_gt_d9
  have hlogx : Real.log (2 ^ 5 : ℝ) ≤ Real.log x :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_pow] at hlogx
  norm_num at hlogx
  linarith

private lemma hasDerivAt_fErr (B x : ℝ) (hB : B ≤ 1.0850) (hx : 32 ≤ x) :
    HasDerivAt (fErr B) (fErr' B x) x := by
  have hdx : 2 ≤ Real.log x - B := two_le_log_sub hB hx
  have hx0 : x ≠ 0 := by linarith
  have hdx0 : Real.log x - B ≠ 0 := by linarith
  have hnum : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hden : HasDerivAt (fun t : ℝ => Real.log t - B) x⁻¹ x :=
    (Real.hasDerivAt_log hx0).sub_const B
  exact (hnum.div hden hdx0).congr_deriv (by unfold fErr'; field_simp)

private lemma antitoneOn_fErr' (B : ℝ) (hB : B ≤ 1.0850) :
    AntitoneOn (fErr' B) (Set.Ici 32) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [show (32 : ℝ) ≤ x from hx]
  set d1 : ℝ := Real.log x - B
  set d2 : ℝ := Real.log y - B
  have hd1 : 2 ≤ d1 := two_le_log_sub hB hx
  have hd2 : 2 ≤ d2 := two_le_log_sub hB hy
  have hd12 : d1 ≤ d2 := sub_le_sub_right (Real.log_le_log hx0 hxy) B
  dsimp [fErr']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (d1 - 1) * d2 ^ 2 - (d2 - 1) * d1 ^ 2 = (d2 - d1) * ((d1 - 1) * (d2 - 1) - 1) := by ring
  have hnonneg : 0 ≤ (d2 - d1) * ((d1 - 1) * (d2 - 1) - 1) := by
    apply mul_nonneg (by linarith)
    nlinarith
  linarith

private lemma fErr_tangent_le {B x c d_lo : ℝ} (hB : B ≤ 1.0850)
    (hx : 32 ≤ x) (hc : 32 ≤ c) (hd_ge : 2 ≤ d_lo) (hd_le : d_lo ≤ Real.log c - B) :
    fErr B x ≤ (c + (d_lo - 1) * x) / d_lo ^ 2 := by
  have hf_cont : ContinuousOn (fErr B) (Set.Ici 32) := fun t ht =>
    (hasDerivAt_fErr B t hB ht).continuousAt.continuousWithinAt
  have hmvt : fErr B x ≤ fErr B c + fErr' B c * (x - c) := by
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · have hcont : ContinuousOn (fErr B) (Set.Icc x c) :=
        hf_cont.mono (fun t ht => le_trans hx ht.1)
      have hderiv : ∀ t ∈ Set.Ioo x c, HasDerivAt (fErr B) (fErr' B t) t := fun t ht =>
        hasDerivAt_fErr B t hB (le_trans hx (le_of_lt ht.1))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fErr B) (fErr' B) hlt hcont hderiv
      have hanti := antitoneOn_fErr' B hB (le_trans hx (le_of_lt hξ.1)) hc (le_of_lt hξ.2)
      rw [hslope, le_div_iff₀ (by linarith)] at hanti
      linarith
    · linarith
    · have hcont : ContinuousOn (fErr B) (Set.Icc c x) :=
        hf_cont.mono (fun t ht => le_trans hc ht.1)
      have hderiv : ∀ t ∈ Set.Ioo c x, HasDerivAt (fErr B) (fErr' B t) t := fun t ht =>
        hasDerivAt_fErr B t hB (le_trans hc (le_of_lt ht.1))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fErr B) (fErr' B) hgt hcont hderiv
      have hanti := antitoneOn_fErr' B hB hc (le_trans hc (le_of_lt hξ.1)) (le_of_lt hξ.1)
      rw [hslope, div_le_iff₀ (by linarith)] at hanti
      linarith
  set dc := Real.log c - B
  have hdc_ge : 2 ≤ dc := two_le_log_sub hB hc
  have hid : fErr B c + fErr' B c * (x - c) = c / dc ^ 2 + ((dc - 1) / dc ^ 2) * x := by
    unfold fErr fErr'
    have hdc0 : dc ≠ 0 := by linarith
    change c / dc + (dc - 1) / dc ^ 2 * (x - c) = c / dc ^ 2 + (dc - 1) / dc ^ 2 * x
    field_simp; ring
  have h1 : c / dc ^ 2 ≤ c / d_lo ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hc0 : 0 ≤ c := by linarith
    have hsq : d_lo ^ 2 ≤ dc ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq hc0
  have h2 : (dc - 1) / dc ^ 2 ≤ (d_lo - 1) / d_lo ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (d_lo - 1) * dc ^ 2 - (dc - 1) * d_lo ^ 2 =
        (dc - d_lo) * ((d_lo - 1) * (dc - 1) - 1) := by ring
    have hnn : 0 ≤ (dc - d_lo) * ((d_lo - 1) * (dc - 1) - 1) := by
      apply mul_nonneg (by linarith); nlinarith
    linarith
  have hx0 : 0 ≤ x := by linarith
  have hcomb : c / dc ^ 2 + (dc - 1) / dc ^ 2 * x ≤ (c + (d_lo - 1) * x) / d_lo ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h2 hx0
    linarith [show (c + (d_lo - 1) * x) / d_lo ^ 2 = c / d_lo ^ 2 + (d_lo - 1) / d_lo ^ 2 * x by ring]
  linarith

private lemma fErr_secant_ge {B a b x d_a d_b : ℝ} (hB : B ≤ 1.0850)
    (ha32 : 32 ≤ a) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hda_ge : Real.log a - B ≤ d_a) (hdb_ge : Real.log b - B ≤ d_b) :
    ((a / d_a) * (b - x) + (b / d_b) * (x - a)) / (b - a) ≤ fErr B x := by
  have hf_cont : ContinuousOn (fErr B) (Set.Ici 32) := fun t ht =>
    (hasDerivAt_fErr B t hB ht).continuousAt.continuousWithinAt
  have hsec : (fErr B a * (b - x) + fErr B b * (x - a)) / (b - a) ≤ fErr B x := by
    by_cases hxa : x = a
    · subst hxa
      have hba : b - x ≠ 0 := by linarith
      exact le_of_eq (by field_simp; ring)
    by_cases hxb_eq : x = b
    · subst hxb_eq
      have hba : x - a ≠ 0 := by linarith
      exact le_of_eq (by field_simp; ring)
    have hax_lt : a < x := lt_of_le_of_ne hax (Ne.symm hxa)
    have hxb_lt : x < b := lt_of_le_of_ne hxb hxb_eq
    have hcont1 : ContinuousOn (fErr B) (Set.Icc a x) :=
      hf_cont.mono (fun t ht => le_trans ha32 ht.1)
    have hderiv1 : ∀ t ∈ Set.Ioo a x, HasDerivAt (fErr B) (fErr' B t) t := fun t ht =>
      hasDerivAt_fErr B t hB (le_trans ha32 (le_of_lt ht.1))
    obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope (fErr B) (fErr' B) hax_lt hcont1 hderiv1
    have hcont2 : ContinuousOn (fErr B) (Set.Icc x b) :=
      hf_cont.mono (fun t ht => le_trans ha32 (le_trans hax ht.1))
    have hderiv2 : ∀ t ∈ Set.Ioo x b, HasDerivAt (fErr B) (fErr' B t) t := fun t ht =>
      hasDerivAt_fErr B t hB (le_trans ha32 (le_trans hax (le_of_lt ht.1)))
    obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope (fErr B) (fErr' B) hxb_lt hcont2 hderiv2
    have hanti := antitoneOn_fErr' B hB (le_trans ha32 (le_of_lt hξ₁.1))
      (le_trans ha32 (le_trans hax (le_of_lt hξ₂.1))) (le_trans (le_of_lt hξ₁.2) (le_of_lt hξ₂.1))
    rw [hslope1, hslope2, div_le_div_iff₀ (by linarith) (by linarith)] at hanti
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlog_a : 0 < Real.log a - B := by linarith [two_le_log_sub hB ha32]
  have hlog_b : 0 < Real.log b - B := by linarith [two_le_log_sub hB (le_trans ha32 (le_of_lt hab))]
  have ha_le : a / d_a ≤ fErr B a :=
    div_le_div_of_nonneg_left (by linarith) hlog_a hda_ge
  have hb_le : b / d_b ≤ fErr B b :=
    div_le_div_of_nonneg_left (by linarith) hlog_b hdb_ge
  have hnum : (a / d_a) * (b - x) + (b / d_b) * (x - a) ≤ fErr B a * (b - x) + fErr B b * (x - a) := by
    have h1 := mul_le_mul_of_nonneg_right ha_le (by linarith : 0 ≤ b - x)
    have h2 := mul_le_mul_of_nonneg_right hb_le (by linarith : 0 ≤ x - a)
    linarith
  exact le_trans (div_le_div_of_nonneg_right hnum (by linarith)) hsec

-- ============================================================
-- Module 5 & Module 1: Certificate Bridge & IVT
-- ============================================================

private lemma smallPrimes_lt32_eq :
    samplePrimes.filter (· < 32) = ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by
  ext p
  simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨h3, _⟩, hp⟩, h32⟩
    interval_cases p <;> revert hp <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨⟨⟨by norm_num, by norm_num⟩, by decide⟩, by norm_num⟩

private lemma samplePrimes_ge32_eq_biUnion :
    samplePrimes.filter (fun p => 32 ≤ p) =
      expectedBuckets.toFinset.biUnion (fun kj => blockPrimes kj.1 kj.2) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, expectedBuckets,
    List.mem_append, List.mem_map, List.mem_range, blockPrimes]
  constructor
  · rintro ⟨hp, hp32⟩
    have hp6 : p ≤ 10 ^ 6 := by simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc] at hp; exact hp.1.2
    by_cases hp14 : p < 16384
    · refine ⟨(Nat.log 2 p, 1), ?_, hp, ?_, ?_⟩
      · left
        have hl5 : 5 ≤ Nat.log 2 p :=
          Nat.le_log_of_pow_le (by norm_num) (by rw [show (2 ^ 5 : ℕ) = 32 by norm_num]; exact hp32)
        have hl13 : Nat.log 2 p ≤ 13 := by
          by_contra h
          have h14 : 14 ≤ Nat.log 2 p := by omega
          have hle_p := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
          have hpow : 2 ^ 14 ≤ 2 ^ Nat.log 2 p := Nat.pow_le_pow_right (by norm_num) h14
          omega
        refine ⟨Nat.log 2 p - 5, by omega, Prod.ext (by omega) rfl⟩
      · simpa using Nat.pow_log_le_self 2 (by omega : p ≠ 0)
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
        simpa [Nat.add_mul, Nat.pow_succ, Nat.mul_comm] using this
    · refine ⟨(14, p / 16384), ?_, hp, ?_, ?_⟩
      · right
        have hq1 : 1 ≤ p / 16384 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
        have hq62 : p / 16384 < 62 := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)
        refine ⟨p / 16384 - 1, by omega, Prod.ext rfl (by omega)⟩
      · exact Nat.div_mul_le_self p 16384
      · have hlt := Nat.lt_mul_div_succ p (by norm_num : 0 < 16384)
        rw [Nat.mul_comm] at hlt
        exact hlt.trans_le (by norm_num)
  · rintro ⟨⟨k, j⟩, hmem, hp, h1, h2⟩
    refine ⟨hp, ?_⟩
    rcases hmem with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h32 : 32 ≤ 2 ^ (i + 5) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 5 ≤ i + 5)
        norm_num at this; exact this
      dsimp at h1; omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h16 : 16384 ≤ (i + 1) * 2 ^ 14 := by nlinarith [show 2 ^ 14 = 16384 by norm_num]
      dsimp at h1; omega

private lemma expectedBuckets_nodup : expectedBuckets.Nodup := by
  decide

private lemma blocks_pair_disj :
    Set.Pairwise (expectedBuckets.toFinset : Set (ℕ × ℕ))
      (fun x y => Disjoint (blockPrimes x.1 x.2) (blockPrimes y.1 y.2)) := by
  rintro ⟨kx, jx⟩ hx ⟨ky, jy⟩ hy hxy
  rw [Finset.disjoint_left]
  intro p hpx hpy
  simp only [blockPrimes, Finset.mem_filter] at hpx hpy
  simp only [Finset.mem_coe, List.mem_toFinset, expectedBuckets, List.mem_append,
    List.mem_map, List.mem_range] at hx hy
  rcases hx with ⟨ix, hix, hx_eq⟩ | ⟨ix, hix, hx_eq⟩ <;>
    rcases hy with ⟨iy, hiy, hy_eq⟩ | ⟨iy, hiy, hy_eq⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy_eq
    have hix_eq : ix = iy := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : ix + 5 + 1 ≤ iy + 5)
        have h2 : (1 + 1) * 2 ^ (ix + 5) = 2 ^ (ix + 5 + 1) := by rw [Nat.pow_succ]; ring
        omega
      · have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : iy + 5 + 1 ≤ ix + 5)
        have h2 : (1 + 1) * 2 ^ (iy + 5) = 2 ^ (iy + 5 + 1) := by rw [Nat.pow_succ]; ring
        omega
    subst hix_eq; exact hxy rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy_eq
    have hpow : (1 + 1) * 2 ^ (ix + 5) ≤ 2 ^ 14 := by
      have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : ix + 6 ≤ 14)
      rw [Nat.pow_succ] at hle; linarith
    have hle2 : 2 ^ 14 ≤ (iy + 1) * 2 ^ 14 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy_eq
    have hpow : (1 + 1) * 2 ^ (iy + 5) ≤ 2 ^ 14 := by
      have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : iy + 6 ≤ 14)
      rw [Nat.pow_succ] at hle; linarith
    have hle2 : 2 ^ 14 ≤ (ix + 1) * 2 ^ 14 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy_eq
    have hix_eq : ix = iy := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (ix + 1 + 1) * 2 ^ 14 ≤ (iy + 1) * 2 ^ 14 := Nat.mul_le_mul_right _ (by omega)
        omega
      · have hle : (iy + 1 + 1) * 2 ^ 14 ≤ (ix + 1) * 2 ^ 14 := Nat.mul_le_mul_right _ (by omega)
        omega
    subst hix_eq; exact hxy rfl

private lemma small_row_bounds
    (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ smallCert) :
    fErr 1.0825 (x.1 : ℝ) ≤ (x.2.2.2.2.1 : ℝ) / 10 ^ 4 ∧
    (x.2.2.2.2.2 : ℝ) / 10 ^ 4 ≤ fErr 1.0850 (x.1 : ℝ) := by
  rcases x with ⟨p, e, L_p, U_p, ub_s, lb_s⟩
  have hr := h_smallCert_all (p, e, L_p, U_p, ub_s, lb_s) hx
  rcases hr with ⟨hlo, hhi, hL, hU, hub, hlb⟩
  have hlog_lo := checkLogLo_sound p 1 e L_p hlo
  have hlog_hi := checkLogHi_sound p 1 e U_p hhi
  simp only [Nat.cast_one, div_one] at hlog_lo hlog_hi
  have hp_mem : p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
    rw [← h_smallCert_map]; exact List.mem_map_of_mem hx
  have hp3 : (3 : ℝ) ≤ p := by
    have : 3 ≤ p := by
      rcases (by simpa using hp_mem : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact_mod_cast this
  have hlog3_le : Real.log 3 ≤ Real.log p := Real.log_le_log (by norm_num) hp3
  have hlog_pos : 0 < Real.log p - 1.0850 := by linarith [log_three_gt_B_hi]
  have hL_pos : (0 : ℝ) < (L_p : ℝ) / 10 ^ 8 - 1.0825 := by
    have : (108250000 : ℝ) < L_p := Nat.cast_lt.mpr hL
    linarith
  have hU_pos : (0 : ℝ) < (U_p : ℝ) / 10 ^ 8 - 1.0850 := by
    have : (108500000 : ℝ) < U_p := Nat.cast_lt.mpr hU
    linarith
  have hubR : (10 ^ 12 : ℝ) * p ≤ (ub_s : ℝ) * ((L_p : ℝ) - 108250000) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hub
    push_cast [Nat.cast_sub (by omega : 108250000 ≤ L_p)] at hc
    norm_num at hc ⊢
    exact hc
  have hlbR : (lb_s : ℝ) * ((U_p : ℝ) - 108500000) ≤ (10 ^ 12 : ℝ) * p := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hlb
    push_cast [Nat.cast_sub (by omega : 108500000 ≤ U_p)] at hc
    norm_num at hc ⊢
    exact hc
  unfold fErr
  constructor
  · have h1 : (p : ℝ) / (Real.log p - 1.0825) ≤ p / ((L_p : ℝ) / 10 ^ 8 - 1.0825) :=
      div_le_div_of_nonneg_left (by linarith) hL_pos (by linarith)
    have h2 : (p : ℝ) / ((L_p : ℝ) / 10 ^ 8 - 1.0825) ≤ (ub_s : ℝ) / 10 ^ 4 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]
      linarith
    linarith
  · have h1 : (lb_s : ℝ) / 10 ^ 4 ≤ (p : ℝ) / ((U_p : ℝ) / 10 ^ 8 - 1.0850) := by
      rw [div_le_div_iff₀ (by norm_num) hU_pos]
      linarith
    have h2 : (p : ℝ) / ((U_p : ℝ) / 10 ^ 8 - 1.0850) ≤ (p : ℝ) / (Real.log p - 1.0850) :=
      div_le_div_of_nonneg_left (by linarith) hlog_pos (by linarith)
    linarith

private lemma bucket_row_bounds
    (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (hx : x ∈ bucketCert) :
    (∑ p ∈ blockPrimes x.1 x.2.1, fErr 1.0825 (p : ℝ)) ≤ (x.2.2.2.2.2.2.2.2.2.2.1 : ℝ) / 10 ^ 4 ∧
    (x.2.2.2.2.2.2.2.2.2.2.2 : ℝ) / 10 ^ 4 ≤ ∑ p ∈ blockPrimes x.1 x.2.1, fErr 1.0850 (p : ℝ) := by
  rcases x with ⟨k, j, cnt, locSum, e_c, L_c, e_a, U_a, e_b, U_b, ub_s, lb_s⟩
  have hr := h_bucketCert_all (k, j, cnt, locSum, e_c, L_c, e_a, U_a, e_b, U_b, ub_s, lb_s) hx
  rcases hr with ⟨hl1, hl2, hlc, hla, hlb, hLc_ge, hUa_gt, hUb_gt, hsa, hsb, hub, hlb_ineq⟩
  have hmem : (k, j) ∈ expectedBuckets := by
    rw [← h_bucketCert_map]; exact List.mem_map_of_mem hx
  simp only [expectedBuckets, List.mem_append, List.mem_map, List.mem_range] at hmem
  have hk_range : 5 ≤ k ∧ k ≤ 14 ∧ 1 ≤ j ∧ j < 2 ^ (20 - k) := by
    rcases hmem with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · refine ⟨by omega, by omega, le_rfl, ?_⟩
      have : 1 ≤ 20 - (i + 5) := by omega
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) this
      omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      have : 2 ^ (20 - 14) = 64 := by norm_num
      omega
  have hblk := lane_eq_block k j (by omega) hk_range.2.2.2
  have hcnt : cnt = blockCnt k j := hl1.symm.trans hblk.1
  have hloc : locSum = blockSum k j := hl2.symm.trans hblk.2
  set a : ℕ := j * 2 ^ k
  set b : ℕ := (j + 1) * 2 ^ k
  set c : ℕ := (a + b) / 2
  set s : ℕ := a * cnt + locSum
  have ha32 : 32 ≤ a := by
    have h2k32 : 32 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk_range.1
      norm_num at this; exact this
    exact le_trans (by norm_num) (Nat.mul_le_mul hk_range.2.2.1 h2k32)
  have hab : a < b := by
    dsimp [a, b]
    rw [Nat.add_mul, Nat.one_mul]
    exact lt_add_of_pos_right _ (Nat.two_pow_pos k)
  have hc_eq : 2 * c = a + b := by
    have h2 : 2 ∣ 2 ^ k := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨t, ht⟩ := h2
    have hab_eq : a + b = 2 * ((2 * j + 1) * t) := by dsimp [a, b]; rw [ht]; ring
    dsimp [c]; rw [hab_eq, Nat.mul_div_right _ (by norm_num)]
  have hc32 : 32 ≤ c := by omega
  have hcard_eq : (blockPrimes k j).card = cnt := hcnt.symm
  have hsum_p : ∑ p ∈ blockPrimes k j, (p : ℝ) = (s : ℝ) := by
    have hnat : ∑ p ∈ blockPrimes k j, p = s := by
      have hcongr : ∑ p ∈ blockPrimes k j, p = ∑ p ∈ blockPrimes k j, ((p - a) + a) := by
        refine Finset.sum_congr rfl (fun p hp => ?_)
        simp only [blockPrimes, Finset.mem_filter] at hp
        omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard_eq]
      dsimp [s]
      have hloc' : ∑ p ∈ blockPrimes k j, (p - a) = locSum := hloc.symm
      rw [hloc']
      ring
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    exact hcast
  have hlogc := checkLogLo_sound c 1 e_c L_c hlc
  have hloga := checkLogHi_sound a 1 e_a U_a hla
  have hlogb := checkLogHi_sound b 1 e_b U_b hlb
  simp only [Nat.cast_one, div_one] at hlogc hloga hlogb
  set d_lo : ℝ := (L_c : ℝ) / 10 ^ 8 - 1.0825
  have hd_lo_ge : 2 ≤ d_lo := by
    have : (108250000 + 2 * 10 ^ 8 : ℝ) ≤ L_c := by exact_mod_cast hLc_ge
    dsimp [d_lo]; linarith
  have hd_lo_le : d_lo ≤ Real.log (c : ℝ) - 1.0825 := by dsimp [d_lo]; linarith
  set d_a : ℝ := (U_a : ℝ) / 10 ^ 8 - 1.0850
  set d_b : ℝ := (U_b : ℝ) / 10 ^ 8 - 1.0850
  have hda_pos : 0 < d_a := by
    have : (108500000 : ℝ) < U_a := Nat.cast_lt.mpr hUa_gt
    dsimp [d_a]; linarith
  have hdb_pos : 0 < d_b := by
    have : (108500000 : ℝ) < U_b := Nat.cast_lt.mpr hUb_gt
    dsimp [d_b]; linarith
  constructor
  · have hpt : ∀ p ∈ blockPrimes k j,
        fErr 1.0825 (p : ℝ) ≤ ((c : ℝ) + (d_lo - 1) * (p : ℝ)) / d_lo ^ 2 := by
      intro p hp
      simp only [blockPrimes, Finset.mem_filter] at hp
      have hp32 : (32 : ℝ) ≤ p := by exact_mod_cast (le_trans ha32 hp.2.1)
      exact fErr_tangent_le (by norm_num) hp32 (by exact_mod_cast hc32) hd_lo_ge hd_lo_le
    have hsum_le := Finset.sum_le_sum hpt
    have hrew : ∑ p ∈ blockPrimes k j, ((c : ℝ) + (d_lo - 1) * (p : ℝ)) / d_lo ^ 2 =
        ((cnt : ℝ) * (c : ℝ) + (d_lo - 1) * (s : ℝ)) / d_lo ^ 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard_eq, ← Finset.mul_sum, hsum_p]
    rw [hrew] at hsum_le
    set D_lo : ℕ := L_c - 108250000
    have hD_lo_ge : 10 ^ 8 ≤ D_lo := by dsimp [D_lo]; omega
    have hubR : (10 ^ 12 : ℝ) * ((10 ^ 8 : ℝ) * cnt * c + ((D_lo : ℝ) - 10 ^ 8) * s) ≤
        (ub_s : ℝ) * (D_lo : ℝ) ^ 2 := by
      have hc : ((10 ^ 12 * (10 ^ 8 * cnt * c + (D_lo - 10 ^ 8) * s) : ℕ) : ℝ) ≤
          ((ub_s * D_lo ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hub
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hD_lo_ge, Nat.cast_ofNat] at hc
      exact hc
    have hD_pos : (0 : ℝ) < D_lo := by
      have htmp : ((10 ^ 8 : ℕ) : ℝ) ≤ D_lo := Nat.cast_le.mpr hD_lo_ge
      have h10 : ((10 ^ 8 : ℕ) : ℝ) = 10 ^ 8 := by norm_num
      rw [h10] at htmp
      linarith
    have hd_lo_eq : d_lo = (D_lo : ℝ) / 10 ^ 8 := by
      have hsub2 : ((L_c - 108250000 : ℕ) : ℝ) = (L_c : ℝ) - 108250000 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      dsimp [d_lo, D_lo]; rw [hsub2]; ring
    have hfin : ((cnt : ℝ) * (c : ℝ) + (d_lo - 1) * (s : ℝ)) / d_lo ^ 2 ≤ (ub_s : ℝ) / 10 ^ 4 := by
      rw [hd_lo_eq, div_pow, div_le_div_iff₀ (div_pos (sq_pos_of_pos hD_pos) (by norm_num)) (by norm_num)]
      have halg : ((cnt : ℝ) * (c : ℝ) + ((D_lo : ℝ) / 10 ^ 8 - 1) * (s : ℝ)) * 10 ^ 4 =
          ((10 ^ 8 : ℝ) * cnt * c + ((D_lo : ℝ) - 10 ^ 8) * s) / 10 ^ 4 := by ring
      have halg2 : (ub_s : ℝ) * ((D_lo : ℝ) ^ 2 / (10 ^ 8 : ℝ) ^ 2) = ((ub_s : ℝ) * (D_lo : ℝ) ^ 2) / 10 ^ 16 := by ring
      rw [halg, halg2, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    exact le_trans hsum_le hfin
  · have hpt : ∀ p ∈ blockPrimes k j,
        (((a : ℝ) / d_a) * ((b : ℝ) - p) + ((b : ℝ) / d_b) * ((p : ℝ) - a)) / ((b : ℝ) - a) ≤
          fErr 1.0850 (p : ℝ) := by
      intro p hp
      simp only [blockPrimes, Finset.mem_filter] at hp
      exact fErr_secant_ge le_rfl (by exact_mod_cast ha32) (by exact_mod_cast hab)
        (by exact_mod_cast hp.2.1) (by exact_mod_cast le_of_lt hp.2.2)
        (by dsimp [d_a]; linarith) (by dsimp [d_b]; linarith)
    have hsum_ge := Finset.sum_le_sum hpt
    have hrew : ∑ p ∈ blockPrimes k j,
        (((a : ℝ) / d_a) * ((b : ℝ) - p) + ((b : ℝ) / d_b) * ((p : ℝ) - a)) / ((b : ℝ) - a) =
        (((a : ℝ) / d_a) * ((cnt : ℝ) * b - s) + ((b : ℝ) / d_b) * ((s : ℝ) - cnt * a)) / ((b : ℝ) - a) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      have hL : ∑ p ∈ blockPrimes k j, ((a : ℝ) / d_a) * ((b : ℝ) - p) =
          ((a : ℝ) / d_a) * ((cnt : ℝ) * b - s) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_eq, hsum_p]
      have hR : ∑ p ∈ blockPrimes k j, ((b : ℝ) / d_b) * ((p : ℝ) - a) =
          ((b : ℝ) / d_b) * ((s : ℝ) - cnt * a) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_p, Finset.sum_const, nsmul_eq_mul, hcard_eq]
      rw [hL, hR]
    rw [hrew] at hsum_ge
    set D_a : ℕ := U_a - 108500000
    set D_b : ℕ := U_b - 108500000
    have hda_eq : d_a = (D_a : ℝ) / 10 ^ 8 := by
      have : ((U_a - 108500000 : ℕ) : ℝ) = (U_a : ℝ) - 108500000 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      dsimp [d_a, D_a]; rw [this]; ring
    have hdb_eq : d_b = (D_b : ℝ) / 10 ^ 8 := by
      have : ((U_b - 108500000 : ℕ) : ℝ) = (U_b : ℝ) - 108500000 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
      dsimp [d_b, D_b]; rw [this]; ring
    have hlbR : (lb_s : ℝ) * ((b : ℝ) - a) * D_a * D_b ≤
        (10 ^ 12 : ℝ) * (a * D_b * ((cnt : ℝ) * b - s) + b * D_a * ((s : ℝ) - cnt * a)) := by
      have hsa' : a * cnt ≤ s := by dsimp [s]; omega
      have hsa'' : cnt * a ≤ s := by rw [Nat.mul_comm]; exact hsa'
      have hc : ((lb_s * (b - a) * D_a * D_b : ℕ) : ℝ) ≤
          ((10 ^ 12 * (a * D_b * (cnt * b - s) + b * D_a * (s - cnt * a)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hlb_ineq
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub (le_of_lt hab), Nat.cast_sub hsb, Nat.cast_sub hsa''] at hc
      exact hc
    have hDa_pos : (0 : ℝ) < D_a := by dsimp [D_a]; have : (108500000 : ℝ) < U_a := Nat.cast_lt.mpr hUa_gt; linarith
    have hDb_pos : (0 : ℝ) < D_b := by dsimp [D_b]; have : (108500000 : ℝ) < U_b := Nat.cast_lt.mpr hUb_gt; linarith
    have hba_pos : (0 : ℝ) < (b : ℝ) - a := by
      have hbaN : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
      rwa [Nat.cast_sub (le_of_lt hab)] at hbaN
    have hfin : (lb_s : ℝ) / 10 ^ 4 ≤
        (((a : ℝ) / d_a) * ((cnt : ℝ) * b - s) + ((b : ℝ) / d_b) * ((s : ℝ) - cnt * a)) / ((b : ℝ) - a) := by
      rw [hda_eq, hdb_eq, div_le_div_iff₀ (by norm_num) hba_pos]
      have hlhs : (((a : ℝ) / ((D_a : ℝ) / 10 ^ 8)) * ((cnt : ℝ) * b - s) +
          ((b : ℝ) / ((D_b : ℝ) / 10 ^ 8)) * ((s : ℝ) - cnt * a)) * 10 ^ 4 =
          (10 ^ 12 * (a * D_b * ((cnt : ℝ) * b - s) + b * D_a * ((s : ℝ) - cnt * a))) / ((D_a : ℝ) * D_b) := by
        have ha0 : (D_a : ℝ) ≠ 0 := ne_of_gt hDa_pos
        have hb0 : (D_b : ℝ) ≠ 0 := ne_of_gt hDb_pos
        field_simp
      rw [hlhs, le_div_iff₀ (mul_pos hDa_pos hDb_pos)]
      linarith
    exact le_trans hfin hsum_ge

private lemma sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (g : α → ℝ) : (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr hl.1), ih hl.2]

private lemma sum_div_le {α : Type*} (l : List α) (f : α → ℝ) (g : α → ℕ) (D : ℝ)
    (h : ∀ x ∈ l, f x ≤ (g x : ℝ) / D) : (l.map f).sum ≤ (l.map (fun x => (g x : ℝ))).sum / D := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_div]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma le_sum_div {α : Type*} (l : List α) (f : α → ℝ) (g : α → ℕ) (D : ℝ)
    (h : ∀ x ∈ l, (g x : ℝ) / D ≤ f x) : (l.map (fun x => (g x : ℝ))).sum / D ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_div]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma sum_fErr_bounds :
    (∑ p ∈ samplePrimes, fErr 1.0825 (p : ℝ)) ≤ 3081085747 ∧
    (3081085747 : ℝ) ≤ ∑ p ∈ samplePrimes, fErr 1.0850 (p : ℝ) := by
  have hsplit : ∀ B : ℝ, ∑ p ∈ samplePrimes, fErr B p =
      (([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).map (fun (p : ℕ) => fErr B (p : ℝ))).sum +
      (expectedBuckets.map (fun kj => ∑ p ∈ blockPrimes kj.1 kj.2, fErr B (p : ℝ))).sum := by
    intro B
    rw [← Finset.sum_filter_add_sum_filter_not samplePrimes (· < 32)]
    have hlt32 : ∑ p ∈ samplePrimes.filter (· < 32), fErr B p =
        (([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).map (fun (p : ℕ) => fErr B (p : ℝ))).sum := by
      have htf : ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).toFinset =
          ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by decide
      have hnodup : ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).Nodup := by decide
      rw [smallPrimes_lt32_eq, ← htf, sum_map_eq_sum_toFinset _ hnodup]
    have hge32 : ∑ p ∈ samplePrimes.filter (fun p => ¬ p < 32), fErr B p =
        (expectedBuckets.map (fun kj => ∑ p ∈ blockPrimes kj.1 kj.2, fErr B (p : ℝ))).sum := by
      have hfilt : samplePrimes.filter (fun p => ¬ p < 32) = samplePrimes.filter (fun p => 32 ≤ p) := by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      rw [hfilt, samplePrimes_ge32_eq_biUnion, Finset.sum_biUnion blocks_pair_disj,
        ← sum_map_eq_sum_toFinset expectedBuckets expectedBuckets_nodup]
    rw [hlt32, hge32]
  have hsmall_list : ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) = smallCert.map (·.1) :=
    h_smallCert_map.symm
  have hsmall_ub : (([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).map (fun (p : ℕ) => fErr 1.0825 (p : ℝ))).sum ≤
      ((smallCert.map (·.2.2.2.2.1)).sum : ℝ) / 10 ^ 4 := by
    rw [hsmall_list, List.map_map]
    simp only [Function.comp_def]
    exact sum_div_le smallCert (fun x => fErr 1.0825 (x.1 : ℝ)) (·.2.2.2.2.1) (10 ^ 4)
      (fun x hx => (small_row_bounds x hx).1)
  have hsmall_lb : ((smallCert.map (·.2.2.2.2.2)).sum : ℝ) / 10 ^ 4 ≤
      (([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).map (fun (p : ℕ) => fErr 1.0850 (p : ℝ))).sum := by
    rw [hsmall_list, List.map_map]
    simp only [Function.comp_def]
    exact le_sum_div smallCert (fun x => fErr 1.0850 (x.1 : ℝ)) (·.2.2.2.2.2) (10 ^ 4)
      (fun x hx => (small_row_bounds x hx).2)
  have hbuck_ub : (expectedBuckets.map (fun kj => ∑ p ∈ blockPrimes kj.1 kj.2, fErr 1.0825 (p : ℝ))).sum ≤
      ((bucketCert.map (·.2.2.2.2.2.2.2.2.2.2.1)).sum : ℝ) / 10 ^ 4 := by
    rw [← h_bucketCert_map, List.map_map]
    simp only [Function.comp_def]
    exact sum_div_le bucketCert (fun x => ∑ p ∈ blockPrimes x.1 x.2.1, fErr 1.0825 (p : ℝ))
      (·.2.2.2.2.2.2.2.2.2.2.1) (10 ^ 4) (fun x hx => (bucket_row_bounds x hx).1)
  have hbuck_lb : ((bucketCert.map (·.2.2.2.2.2.2.2.2.2.2.2)).sum : ℝ) / 10 ^ 4 ≤
      (expectedBuckets.map (fun kj => ∑ p ∈ blockPrimes kj.1 kj.2, fErr 1.0850 (p : ℝ))).sum := by
    rw [← h_bucketCert_map, List.map_map]
    simp only [Function.comp_def]
    exact le_sum_div bucketCert (fun x => ∑ p ∈ blockPrimes x.1 x.2.1, fErr 1.0850 (p : ℝ))
      (·.2.2.2.2.2.2.2.2.2.2.2) (10 ^ 4) (fun x hx => (bucket_row_bounds x hx).2)
  have htot1 : ((smallCert.map (·.2.2.2.2.1)).sum : ℝ) + ((bucketCert.map (·.2.2.2.2.2.2.2.2.2.2.1)).sum : ℝ) ≤
      3081085747 * 10 ^ 4 := by
    have hc := (Nat.cast_le (α := ℝ)).mpr h_totals.1
    push_cast at hc
    norm_num at hc ⊢
    exact hc
  have htot2 : (3081085747 * 10 ^ 4 : ℝ) ≤
      ((smallCert.map (·.2.2.2.2.2)).sum : ℝ) + ((bucketCert.map (·.2.2.2.2.2.2.2.2.2.2.2)).sum : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr h_totals.2
    push_cast at hc
    norm_num at hc ⊢
    exact hc
  constructor
  · rw [hsplit 1.0825]
    linarith
  · rw [hsplit 1.0850]
    linarith

-- ============================================================
-- Module 1: IVT & Strict Monotonicity Assembly
-- ============================================================

private lemma meanError_le_zero : meanError 1.0825 ≤ 0 := by
  unfold meanError
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
  have hrew : ∑ p ∈ samplePrimes, ((p : ℝ) / (Real.log p - 1.0825) - Nat.primeCounting p - 1) =
      (∑ p ∈ samplePrimes, fErr 1.0825 (p : ℝ)) -
      (∑ p ∈ samplePrimes, ((Nat.primeCounting p : ℝ) + 1)) := by
    simp only [fErr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => by ring)
  rw [hrew, sum_primeCounting_add_one]
  linarith [sum_fErr_bounds.1]

private lemma zero_le_meanError : 0 ≤ meanError 1.0850 := by
  unfold meanError
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have hrew : ∑ p ∈ samplePrimes, ((p : ℝ) / (Real.log p - 1.0850) - Nat.primeCounting p - 1) =
      (∑ p ∈ samplePrimes, fErr 1.0850 (p : ℝ)) -
      (∑ p ∈ samplePrimes, ((Nat.primeCounting p : ℝ) + 1)) := by
    simp only [fErr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => by ring)
  rw [hrew, sum_primeCounting_add_one]
  linarith [sum_fErr_bounds.2]

private lemma samplePrimes_nonempty : samplePrimes.Nonempty :=
  ⟨3, by simp [samplePrimes]; decide⟩

private lemma meanError_continuousOn : ContinuousOn meanError (Set.Icc (1.0825 : ℝ) 1.0850) := by
  unfold meanError
  refine ContinuousOn.div_const ?_ _
  refine continuousOn_finsetSum _ (fun p hp => ?_)
  have hp3 : (3 : ℝ) ≤ p := by
    simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc] at hp
    exact_mod_cast hp.1.1
  have hlog : Real.log 3 ≤ Real.log p := Real.log_le_log (by norm_num) hp3
  refine ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.div continuousOn_const
    (continuousOn_const.sub continuousOn_id) ?_) continuousOn_const) continuousOn_const
  intro B hB
  exact ne_of_gt (by linarith [log_three_gt_B_hi, hB.2])

private lemma meanError_strictMonoOn : StrictMonoOn meanError (Set.Iio (Real.log 3)) := by
  intro B₁ hB₁ B₂ hB₂ hlt
  unfold meanError
  have hcard_pos : (0 : ℝ) < samplePrimes.card := by
    exact_mod_cast samplePrimes_nonempty.card_pos
  refine div_lt_div_of_pos_right ?_ hcard_pos
  refine Finset.sum_lt_sum (fun p hp => ?_) ?_
  · have hp3 : (3 : ℝ) ≤ p := by
      simp only [samplePrimes, Finset.mem_filter, Finset.mem_Icc] at hp
      exact_mod_cast hp.1.1
    have hlog : Real.log 3 ≤ Real.log p := Real.log_le_log (by norm_num) hp3
    have hden2 : 0 < Real.log p - B₂ := by linarith [show B₂ < Real.log 3 from hB₂]
    have hdiv : (p : ℝ) / (Real.log p - B₁) ≤ (p : ℝ) / (Real.log p - B₂) :=
      (div_lt_div_of_pos_left (by linarith) hden2 (by linarith)).le
    linarith
  · refine ⟨3, by simp [samplePrimes]; decide, ?_⟩
    have hden2 : 0 < Real.log 3 - B₂ := by linarith [show B₂ < Real.log 3 from hB₂]
    have hdiv : ((3 : ℕ) : ℝ) / (Real.log ((3 : ℕ) : ℝ) - B₁) <
        ((3 : ℕ) : ℝ) / (Real.log ((3 : ℕ) : ℝ) - B₂) :=
      div_lt_div_of_pos_left (by norm_num) hden2 (by linarith)
    linarith

private theorem proof_main :
    ∃ B₀ : ℝ,
      B₀ < Real.log 3 ∧ meanError B₀ = 0 ∧
      B₀ ∈ Set.Icc (1.0825 : ℝ) 1.0850 ∧
      ∀ B : ℝ, B < Real.log 3 → meanError B = 0 → B = B₀ := by
  have hivt := intermediate_value_Icc (by norm_num : (1.0825 : ℝ) ≤ 1.0850) meanError_continuousOn
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (meanError 1.0825) (meanError 1.0850) :=
    ⟨meanError_le_zero, zero_le_meanError⟩
  obtain ⟨B₀, hB₀_mem, hB₀_val⟩ := hivt hzero_mem
  refine ⟨B₀, lt_of_le_of_lt hB₀_mem.2 log_three_gt_B_hi, hB₀_val, hB₀_mem, ?_⟩
  intro B hB_lt hB_val
  rcases lt_trichotomy B B₀ with hlt | rfl | hgt
  · have := meanError_strictMonoOn hB_lt (lt_of_le_of_lt hB₀_mem.2 log_three_gt_B_hi) hlt
    linarith
  · rfl
  · have := meanError_strictMonoOn (lt_of_le_of_lt hB₀_mem.2 log_three_gt_B_hi) hB_lt hgt
    linarith

end ProofImpl


theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02623.main := proof_main
