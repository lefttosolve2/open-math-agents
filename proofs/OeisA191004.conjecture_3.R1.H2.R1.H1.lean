import OMAReductions.R_OeisA191004_conjecture_3_R1_H2_R1

/-!
# Proof of OeisA191004.conjecture_3.R1.H2.R1.H1

Verifies the finite range `100000 < m ≤ 2000000` via a 1-bit odd-prime sieve
with shift-OR coverage by primes `q = 2*s^2 - 1` and explicit survivor witnesses.
-/

namespace OMA.P_OeisA191004_conjecture_3_R1_H2_R1_H1

private def LIM : ℕ := 1000000

private def apDoubleCap (full : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | _ + 1, _, 0 => 0
  | k + 1, s, pm + 1 =>
    if LIM ≤ s then pm + 1
    else
      let m := pm + 1
      apDoubleCap full k (2 * s) ((m ||| (m <<< s)) &&& full)

private def sieveStep (full d : ℕ) : ℕ → ℕ
  | 0 => 0
  | pm + 1 =>
    let m := pm + 1
    if m.testBit (d / 2) then
      m &&& (full ^^^ apDoubleCap full 20 d (1 <<< ((d * d - 1) / 2)))
    else m

private def sieveLoop (full : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, 0, m => m
  | j, k + 1, m => sieveLoop full (j + 1) k (sieveStep full (2 * j + 3) m)

private def buildOddPrimes : ℕ → ℕ
  | 0 => 0
  | f1 + 1 =>
    let full := f1 + 1
    sieveLoop full 0 706 (full - 1)

private def oddPrimeMask : ℕ := buildOddPrimes ((1 <<< LIM) - 1)

private def qsList : List ℕ := [
  2, 3, 4, 6, 7, 8, 10, 11, 13, 15, 17, 18, 21, 22, 24,
  25, 28, 34, 36, 38, 39, 41, 42, 43, 45, 46, 49, 50, 52, 56,
  59, 62, 63, 64, 69, 73, 76, 80, 81, 85, 87, 91, 92, 95, 98,
  102, 108, 109, 112, 113, 115, 118, 125, 126, 127, 132, 134, 137, 140, 141,
  143, 153, 154, 155, 157, 158, 160, 164, 165, 171, 172, 178, 179, 181, 183,
  185, 186, 188, 192, 196, 197, 199, 200, 204, 206, 211, 214, 220, 228, 231,
  232, 237, 238, 242, 245, 248, 249, 251, 256, 259, 263, 265, 266, 270, 273,
  274, 277, 280, 288, 291, 293, 294, 295, 297, 300, 301, 304, 305, 311, 312,
  321, 322, 323, 329, 332, 335, 339, 346, 353, 363, 364, 365, 367, 372, 374,
  375, 378, 379, 384, 386, 391, 402, 406, 409, 410, 414, 416, 419, 426, 427,
  433, 435, 437, 440, 441, 442, 444, 447, 448, 452, 455, 458, 459, 465, 466,
  468, 470, 472, 475, 482, 486, 487, 489, 498, 501, 505, 508, 512, 514, 517,
  519, 526, 528, 532, 533, 535, 539, 542, 546, 549, 552, 556, 559, 563, 567,
  570, 571, 573, 577, 580, 582, 595, 602, 606, 608, 610, 617, 619, 620, 622,
  623, 634, 636, 650, 651, 652, 654, 659, 671, 675, 679, 689, 690, 693, 696,
  701, 703, 706
]

private def halfPrimesList : List ℕ := [
  100834, 102122, 105022, 105346, 111646, 113746, 115426, 120886, 122986, 123502,
  125842, 126886, 134494, 139822, 144574, 148594, 178426, 192706, 194302, 198082,
  198166, 205762, 207238, 207406, 212866, 219586, 240586, 247306, 261682, 266878,
  274438, 281326, 293602, 293842, 295102, 316606, 322906, 326962, 349702, 355246,
  369106, 407746, 414886, 441106, 464026, 465046, 504346, 542482, 578686, 587266,
  590866, 629086, 658246, 756022, 767446, 828166, 871186, 1059922, 1970986
]

private def primePowsList : List (ℕ × ℕ × ℕ) := [
  (103822, 47, 2), (108412, 108413, 0), (112066, 112067, 0), (113536, 113537, 0), (113716, 113717, 0),
  (121726, 121727, 0), (127816, 127817, 0), (129916, 129917, 0), (144406, 144407, 0), (149026, 149027, 0),
  (151336, 151337, 0), (154066, 154067, 0), (154732, 154733, 0), (155002, 155003, 0), (159286, 159287, 0),
  (161122, 161123, 0), (167392, 167393, 0), (179056, 179057, 0), (182122, 182123, 0), (190606, 190607, 0),
  (195442, 195443, 0), (200182, 200183, 0), (201202, 201203, 0), (204796, 204797, 0), (207796, 207797, 0),
  (209212, 209213, 0), (210256, 210257, 0), (215062, 215063, 0), (217696, 217697, 0), (219376, 219377, 0),
  (248356, 248357, 0), (278806, 278807, 0), (280276, 280277, 0), (281116, 281117, 0), (285496, 285497, 0),
  (290986, 290987, 0), (301906, 301907, 0), (306586, 306587, 0), (314926, 314927, 0), (328786, 328787, 0),
  (337396, 337397, 0), (338866, 338867, 0), (344956, 344957, 0), (357262, 357263, 0), (363016, 363017, 0),
  (381076, 381077, 0), (446596, 446597, 0), (452392, 452393, 0), (525136, 525137, 0), (593902, 593903, 0),
  (653152, 653153, 0), (680326, 680327, 0), (697756, 697757, 0), (703216, 703217, 0), (1360222, 1360223, 0)
]

private def zWitsList : List (ℕ × ℕ × ℕ) := [
  (101146, 452, 97127), (102226, 722, 81929), (103846, 457, 101537), (105892, 464, 98873), (110104, 478, 93557),
  (110302, 484, 83003), (111076, 487, 81047), (111436, 488, 80897), (113872, 494, 81293), (116266, 491, 99173),
  (116770, 484, 115343), (120256, 494, 113213), (121672, 509, 90203), (123556, 503, 111767), (124396, 521, 79103),
  (127396, 511, 114743), (127846, 506, 127163), (130696, 512, 129197), (131566, 523, 110777), (132292, 521, 118583),
  (132352, 541, 76403), (134746, 532, 107687), (136832, 373, 132241), (138232, 660, 96431), (138694, 548, 92867),
  (138904, 532, 128477), (148396, 566, 101273), (150118, 563, 116657), (154120, 557, 150107), (157312, 581, 111443),
  (159322, 895, 150503), (161512, 599, 89963), (162172, 599, 93263), (162886, 601, 92033), (165952, 914, 154691),
  (166132, 586, 143873), (166876, 596, 123953), (167926, 581, 164513), (172006, 599, 142433), (177712, 629, 97283),
  (185356, 616, 167873), (187246, 614, 182243), (191146, 628, 166967), (191614, 628, 169307), (191806, 643, 132137),
  (194512, 629, 181283), (195436, 626, 193433), (196762, 783, 151163), (199216, 634, 192173), (200056, 644, 170813),
  (202336, 649, 169283), (202786, 641, 192173), (202996, 658, 149057), (207082, 804, 156749), (207322, 676, 122663),
  (208132, 646, 206033), (208306, 668, 149087), (218956, 673, 188927), (221686, 682, 178187), (222202, 686, 169823),
  (225046, 673, 219377), (231082, 719, 121493), (239116, 692, 237857), (239452, 701, 214463), (243946, 709, 214373),
  (244966, 742, 123707), (246004, 713, 213287), (247096, 703, 247067), (248968, 722, 202277), (263056, 733, 240707),
  (265282, 746, 213383), (268156, 737, 254447), (270964, 737, 268487), (273136, 743, 261587), (274876, 746, 261353),
  (276736, 782, 160637), (280780, 758, 254777), (285862, 766, 255803), (286912, 761, 276323), (288352, 796, 174533),
  (295984, 776, 275573), (298000, 796, 222773), (306862, 809, 225353), (312922, 809, 255653), (319012, 809, 286103),
  (327412, 996, 307859), (329752, 829, 274283), (332692, 1413, 331871), (347266, 842, 318407), (352786, 841, 349373),
  (356506, 854, 323903), (358816, 853, 338867), (368476, 883, 283007), (405604, 901, 404423), (433912, 1143, 424493),
  (437116, 949, 384383), (449872, 989, 293123), (456772, 976, 378713), (480196, 992, 432857), (500356, 1037, 351047),
  (503632, 1004, 502133), (509932, 1272, 333563), (532696, 1033, 529307), (538672, 1039, 534323), (546472, 1046, 544133),
  (576082, 1084, 530303), (598132, 1121, 477383), (610396, 1129, 502703), (616906, 1136, 503543), (641476, 1136, 626393),
  (678016, 1178, 614717), (700486, 1204, 603203), (706102, 1488, 514433), (708676, 1193, 696887), (781012, 1256, 749993),
  (801496, 1276, 751133), (917596, 1361, 883343), (1077070, 1481, 998633), (1089082, 1481, 1058693), (1097776, 1517, 886307),
  (1147156, 1516, 1139273), (1261816, 1613, 1105547), (1432672, 1711, 1308323), (1651336, 1834, 1529573)
]

private def covStep (P : ℕ) (cov s : ℕ) : ℕ :=
  let r := s * s - 1
  cov ||| ((P >>> r) <<< (2 * r + 1))

private def covLoop (P : ℕ) : List ℕ → ℕ → ℕ
  | [], cov => cov
  | s :: rest, cov =>
    match covStep P cov s with
    | 0 => covLoop P rest 0
    | c1 + 1 => covLoop P rest (c1 + 1)

private def survMaskFromList : List ℕ → ℕ → ℕ
  | [], acc => acc
  | m :: rest, acc =>
    match acc ||| (1 <<< (m / 2)) with
    | 0 => survMaskFromList rest 0
    | a1 + 1 => survMaskFromList rest (a1 + 1)

private def allSurvMask : ℕ :=
  survMaskFromList (halfPrimesList ++ primePowsList.map Prod.fst ++ zWitsList.map Prod.fst) 0

private def targetMask : ℕ :=
  ((1 <<< (LIM + 1)) - 1) ^^^ ((1 <<< 50001) - 1)

private def checkQs (P : ℕ) (l : List ℕ) : Bool :=
  l.all fun s => decide (1 ≤ s) && decide (s * s - 1 < LIM) && P.testBit (s * s - 1)

private def checkHalfPrimes (P : ℕ) (l : List ℕ) : Bool :=
  l.all fun m => decide (m % 4 = 2) && decide (m / 4 < LIM) && P.testBit (m / 4)

private def checkPrimePows (P : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  l.all fun ⟨m, r, k⟩ =>
    decide (r % 2 = 1) && decide (r / 2 < LIM) && P.testBit (r / 2) && decide (m + 1 = r ^ (k + 1))

private def checkZWits (P : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  l.all fun ⟨m, z, p⟩ =>
    decide (Nat.gcd z (m + 1) = 1) &&
    decide (p < m + 1) &&
    decide (m ≤ 2 * p) &&
    decide ((2 * z * z + p) % (m + 1) = 0) &&
    decide (p % 2 = 1) && decide (p / 2 < LIM) && P.testBit (p / 2) &&
    decide ((m - p) % 2 = 1) && decide ((m - p) / 2 < LIM) && P.testBit ((m - p) / 2)

private def verifyWith : ℕ → Bool
  | 0 => false
  | p1 + 1 =>
    let P := p1 + 1
    checkQs P qsList &&
    checkHalfPrimes P halfPrimesList &&
    checkPrimePows P primePowsList &&
    checkZWits P zWitsList &&
    match covLoop P qsList 0 with
    | 0 => false
    | c1 + 1 =>
      let cov := c1 + 1
      match allSurvMask with
      | 0 => false
      | s1 + 1 =>
        let sm := s1 + 1
        match targetMask with
        | 0 => false
        | t1 + 1 =>
          let tm := t1 + 1
          (((cov ||| sm) &&& tm) == tm)

private theorem verify_ok : verifyWith oddPrimeMask = true := by
  decide +kernel

-- Bitwise helpers
private theorem testBit_pow_two_sub_one (n i : ℕ) :
    ((1 <<< n) - 1).testBit i = decide (i < n) := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one n i

private theorem apDoubleCap_testBit_true (full : ℕ)
    (hfull : ∀ i < LIM, full.testBit i = true) :
    ∀ k s m x, x < LIM → m.testBit x = true →
      ∀ t < 2 ^ k, x + t * s < LIM →
      (apDoubleCap full k s m).testBit (x + t * s) = true := by
  intro k
  induction k with
  | zero =>
    intro s m x _ hmx t ht _
    have ht0 : t = 0 := by omega
    subst ht0
    simpa [apDoubleCap] using hmx
  | succ k ih =>
    intro s m x hx hmx t ht hxt
    cases m with
    | zero => simp at hmx
    | succ pm =>
      simp only [apDoubleCap]
      by_cases hs : LIM ≤ s
      · rw [if_pos hs]
        have ht0 : t = 0 := by
          by_contra hne
          have : 1 * LIM ≤ t * s := Nat.mul_le_mul (Nat.pos_of_ne_zero hne) hs
          omega
        subst ht0
        simpa using hmx
      · rw [if_neg hs]
        set q := t / 2
        set r := t % 2
        have hq : q < 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        have hr : r = 0 ∨ r = 1 := by omega
        have hxr : x + r * s < LIM := by
          have hle : r * s ≤ t * s := Nat.mul_le_mul_right s (by omega)
          omega
        have hbit : (((pm + 1) ||| ((pm + 1) <<< s)) &&& full).testBit (x + r * s) = true := by
          rw [Nat.testBit_and, hfull _ hxr, Bool.and_true, Nat.testBit_or]
          rcases hr with h | h
          · simp [h, hmx]
          · simp [h, Nat.testBit_shiftLeft, hmx]
        have heq : x + t * s = (x + r * s) + q * (2 * s) := by
          have : t = 2 * q + r := (Nat.div_add_mod t 2).symm
          rw [this]
          ring
        rw [heq]
        exact ih (2 * s) (((pm + 1) ||| ((pm + 1) <<< s)) &&& full) (x + r * s) hxr hbit q hq (by omega)

private theorem apDoubleCap_only_multiples (full d : ℕ) :
    ∀ k s m, d ∣ s →
      (∀ i, m.testBit i = true → d ∣ 2 * i + 1 ∧ d * d ≤ 2 * i + 1) →
      ∀ i, (apDoubleCap full k s m).testBit i = true → d ∣ 2 * i + 1 ∧ d * d ≤ 2 * i + 1 := by
  intro k
  induction k with
  | zero => intro s m _ hm i hi; exact hm i hi
  | succ k ih =>
    intro s m hds hm i hi
    cases m with
    | zero => simp [apDoubleCap] at hi
    | succ pm =>
      simp only [apDoubleCap] at hi
      by_cases hs : LIM ≤ s
      · rw [if_pos hs] at hi
        exact hm i hi
      · rw [if_neg hs] at hi
        apply ih (2 * s) (((pm + 1) ||| ((pm + 1) <<< s)) &&& full) (dvd_mul_of_dvd_right hds 2) _ i hi
        intro j hj
        rw [Nat.testBit_and, Nat.testBit_or] at hj
        have h1 : (pm + 1).testBit j = true ∨ ((pm + 1) <<< s).testBit j = true := by
          rcases Bool.and_eq_true _ _ |>.mp hj with ⟨hor, _⟩
          exact Bool.or_eq_true _ _ |>.mp hor
        rcases h1 with h | h
        · exact hm j h
        · rw [Nat.testBit_shiftLeft] at h
          have hge : s ≤ j := by
            have := (Bool.and_eq_true _ _ |>.mp h).1
            exact decide_eq_true_eq.mp this
          have hsub : (pm + 1).testBit (j - s) = true := (Bool.and_eq_true _ _ |>.mp h).2
          obtain ⟨hdvd, hsq⟩ := hm (j - s) hsub
          have heq : 2 * j + 1 = (2 * (j - s) + 1) + 2 * s := by omega
          rw [heq]
          exact ⟨dvd_add hdvd (dvd_mul_of_dvd_right hds 2), by omega⟩

private theorem sieveStep_mono (full d m i : ℕ)
    (h : (sieveStep full d m).testBit i = true) : m.testBit i = true := by
  cases m with
  | zero => simp [sieveStep] at h
  | succ pm =>
    simp only [sieveStep] at h
    split_ifs at h with hb
    · rw [Nat.testBit_and] at h
      exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact h

private theorem sieveStep_preserves_primes (full d m i : ℕ)
    (hfull : ∀ x < LIM, full.testBit x = true)
    (hd_odd : d % 2 = 1) (hd_ge : 3 ≤ d)
    (hi : i < LIM) (hp : (2 * i + 1).Prime) (hm : m.testBit i = true) :
    (sieveStep full d m).testBit i = true := by
  cases m with
  | zero => simp at hm
  | succ pm =>
    simp only [sieveStep]
    split_ifs with hb
    · rw [Nat.testBit_and, Nat.testBit_xor, hm, hfull i hi]
      have hfalse : (apDoubleCap full 20 d (1 <<< ((d * d - 1) / 2))).testBit i = false := by
        cases hval : (apDoubleCap full 20 d (1 <<< ((d * d - 1) / 2))).testBit i with
        | false => rfl
        | true =>
          have hbase : ∀ x, (1 <<< ((d * d - 1) / 2)).testBit x = true → d ∣ 2 * x + 1 ∧ d * d ≤ 2 * x + 1 := by
            intro x hx
            rw [Nat.testBit_shiftLeft] at hx
            have hge : (d * d - 1) / 2 ≤ x := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hx).1
            have hbit : (1 : ℕ).testBit (x - (d * d - 1) / 2) = true := (Bool.and_eq_true _ _ |>.mp hx).2
            have hzero : x - (d * d - 1) / 2 = 0 := by
              cases hdiff : x - (d * d - 1) / 2 with
              | zero => rfl
              | succ t => simp [hdiff, Nat.testBit_succ] at hbit
            have hx_eq : x = (d * d - 1) / 2 := by omega
            have hdd_odd : (d * d) % 2 = 1 := by rw [Nat.mul_mod, hd_odd]
            have h2x : 2 * x + 1 = d * d := by
              have : 1 ≤ d * d := by nlinarith
              omega
            rw [h2x]
            exact ⟨dvd_mul_right d d, le_refl _⟩
          obtain ⟨hdvd, hsq⟩ := apDoubleCap_only_multiples full d 20 d _ (dvd_refl d) hbase i hval
          rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
          · omega
          · nlinarith
      rw [hfalse]
      rfl
    · exact hm

private theorem sieveStep_clears (full d m i : ℕ)
    (hfull : ∀ x < LIM, full.testBit x = true)
    (hd_odd : d % 2 = 1) (hd_ge : 3 ≤ d)
    (hi : i < LIM)
    (hm_d : m.testBit (d / 2) = true)
    (hsq : d * d ≤ 2 * i + 1)
    (hdvd : d ∣ 2 * i + 1) :
    (sieveStep full d m).testBit i = false := by
  cases m with
  | zero => simp [sieveStep]
  | succ pm =>
    simp only [sieveStep, hm_d, ↓reduceIte]
    rw [Nat.testBit_and, Nat.testBit_xor, hfull i hi]
    obtain ⟨u, hu⟩ := hdvd
    have hu_odd : u % 2 = 1 := by
      have : (d * u) % 2 = 1 := by omega
      rw [Nat.mul_mod, hd_odd] at this
      omega
    have hu_ge : d ≤ u := by nlinarith
    set t := (u - d) / 2
    have ha : (d * d - 1) / 2 < LIM := by omega
    have hidx : (d * d - 1) / 2 + t * d = i := by
      have h1 : 2 * ((d * d - 1) / 2) = d * d - 1 := by
        have : (d * d) % 2 = 1 := by rw [Nat.mul_mod, hd_odd]
        omega
      have h2 : 2 * t = u - d := by omega
      have h3 : d * d ≥ 1 := by nlinarith
      have h4 : 2 * ((d * d - 1) / 2 + t * d) + 1 = d * u := by
        have : 2 * (t * d) = (u - d) * d := by nlinarith
        have : d * u = d * d + (u - d) * d := by
          have := Nat.sub_add_cancel hu_ge
          nlinarith
        omega
      omega
    have ht_lt : t < 2 ^ 20 := by
      have htd : t * d < LIM := by omega
      have ht3 : t * 3 ≤ t * d := Nat.mul_le_mul_left t hd_ge
      unfold LIM at htd
      omega
    have h1bit : (1 <<< ((d * d - 1) / 2)).testBit ((d * d - 1) / 2) = true := by
      rw [Nat.testBit_shiftLeft]
      simp
    have hmark : (apDoubleCap full 20 d (1 <<< ((d * d - 1) / 2))).testBit i = true := by
      rw [← hidx]
      exact apDoubleCap_testBit_true full hfull 20 d (1 <<< ((d * d - 1) / 2))
        ((d * d - 1) / 2) ha h1bit t ht_lt (by omega)
    rw [hmark]
    simp

private theorem sieveLoop_inv (full : ℕ)
    (hfull : ∀ x < LIM, full.testBit x = true) :
    ∀ k j m,
      (∀ i < LIM, (2 * i + 1).Prime → m.testBit i = true) →
      (∀ i < LIM, m.testBit i = true →
        1 ≤ i ∧ ∀ d, 3 ≤ d → d < 2 * j + 3 → d % 2 = 1 → d * d ≤ 2 * i + 1 → ¬ (d ∣ 2 * i + 1)) →
      (∀ i < LIM, (2 * i + 1).Prime → (sieveLoop full j k m).testBit i = true) ∧
      (∀ i < LIM, (sieveLoop full j k m).testBit i = true →
        1 ≤ i ∧ ∀ d, 3 ≤ d → d < 2 * (j + k) + 3 → d % 2 = 1 → d * d ≤ 2 * i + 1 → ¬ (d ∣ 2 * i + 1)) := by
  intro k
  induction k with
  | zero =>
    intro j m hpr hinv
    exact ⟨hpr, hinv⟩
  | succ k ih =>
    intro j m hpr hinv
    have hpr_next : ∀ i < LIM, (2 * i + 1).Prime → (sieveStep full (2 * j + 3) m).testBit i = true := by
      intro i hi hp
      exact sieveStep_preserves_primes full (2 * j + 3) m i hfull (by omega) (by omega) hi hp (hpr i hi hp)
    have hinv_next :
        ∀ i' < LIM, (sieveStep full (2 * j + 3) m).testBit i' = true →
          1 ≤ i' ∧ ∀ d, 3 ≤ d → d < 2 * (j + 1) + 3 → d % 2 = 1 → d * d ≤ 2 * i' + 1 → ¬ (d ∣ 2 * i' + 1) := by
      intro i' hi' hbit'
      have hm' : m.testBit i' = true := sieveStep_mono full (2 * j + 3) m i' hbit'
      obtain ⟨h1, hold⟩ := hinv i' hi' hm'
      refine ⟨h1, ?_⟩
      intro d hd3 hdlt hdodd hdsq hdvd
      by_cases heq : d = 2 * j + 3
      · subst heq
        by_cases hmd : m.testBit ((2 * j + 3) / 2) = true
        · have hcl := sieveStep_clears full (2 * j + 3) m i' hfull (by omega) (by omega) hi' hmd hdsq hdvd
          rw [hcl] at hbit'
          cases hbit'
        · have hnotp : ¬ (2 * j + 3).Prime := by
            intro hp
            have hidx_lt : (2 * j + 3) / 2 < LIM := by
              have hle1 : 2 * j + 3 ≤ (2 * j + 3) * (2 * j + 3) := Nat.le_mul_self _
              omega
            have h2eq : 2 * ((2 * j + 3) / 2) + 1 = 2 * j + 3 := by omega
            have htrue := hpr ((2 * j + 3) / 2) hidx_lt (h2eq.symm ▸ hp)
            exact hmd htrue
          set q := (2 * j + 3).minFac
          have hqp : q.Prime := Nat.minFac_prime (by omega)
          have hqdvd : q ∣ 2 * j + 3 := Nat.minFac_dvd _
          have hqsq : q * q ≤ 2 * j + 3 := by
            have := Nat.minFac_sq_le_self (by omega : 0 < 2 * j + 3) hnotp
            nlinarith
          have hqodd : q % 2 = 1 := by
            rcases hqp.eq_two_or_odd with h2 | hodd
            · rw [h2] at hqdvd
              omega
            · exact hodd
          have hq3 : 3 ≤ q := by have := hqp.two_le; omega
          have hqlt : q < 2 * j + 3 := by nlinarith
          exact hold q hq3 hqlt hqodd (by nlinarith) (dvd_trans hqdvd hdvd)
      · exact hold d hd3 (by omega) hdodd hdsq hdvd
    have hres := ih (j + 1) (sieveStep full (2 * j + 3) m) hpr_next hinv_next
    simpa [sieveLoop, show j + 1 + k = j + (k + 1) by omega] using hres

private theorem oddPrimeMask_sound (i : ℕ) (hi : i < LIM)
    (hb : oddPrimeMask.testBit i = true) : (2 * i + 1).Prime := by
  have hfull_pos : 0 < (1 <<< LIM) - 1 := by
    rw [Nat.shiftLeft_eq, one_mul]
    have : 1 < 2 ^ LIM := Nat.one_lt_two_pow (by decide : LIM ≠ 0)
    omega
  set full := (1 <<< LIM) - 1
  have hfull_eq : buildOddPrimes full = sieveLoop full 0 706 (full - 1) := by
    cases h : full with
    | zero => omega
    | succ f1 => simp [buildOddPrimes]
  have hfull_bit : ∀ x < LIM, full.testBit x = true := by
    intro x hx
    simp [full, testBit_pow_two_sub_one, hx]
  have hm0_bit : ∀ x, (full - 1).testBit x = decide (1 ≤ x ∧ x < LIM) := by
    intro x
    have hsub : full - 1 = full ^^^ 1 := by
      have hodd : full % 2 = 1 := by
        have := hfull_bit 0 (by decide)
        rw [Nat.testBit_zero] at this
        simpa using this
      have : full = 2 * (full / 2) + 1 := by omega
      have h1 : full - 1 = 2 * (full / 2) := by omega
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor]
      cases k with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero]
        have h0 : (full - 1) % 2 = 0 := by omega
        simp [hodd, h0]
      | succ k =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have : (1 : ℕ).testBit (k + 1) = false := by simp [Nat.testBit_succ]
        rw [this, Bool.xor_false]
        have : full / 2 = (full - 1) / 2 := by omega
        simp [this]
    rw [hsub, Nat.testBit_xor]
    cases x with
    | zero =>
      rw [hfull_bit 0 (by decide)]
      simp
    | succ x =>
      have : (1 : ℕ).testBit (x + 1) = false := by simp [Nat.testBit_succ]
      rw [this, Bool.xor_false]
      simp [full, testBit_pow_two_sub_one]
  have hbase_pr : ∀ x < LIM, (2 * x + 1).Prime → (full - 1).testBit x = true := by
    intro x hx hp
    rw [hm0_bit]
    have hx1 : 1 ≤ x := by
      cases x with
      | zero => exact absurd hp (by decide)
      | succ _ => omega
    simp [hx1, hx]
  have hbase_inv : ∀ x < LIM, (full - 1).testBit x = true →
      1 ≤ x ∧ ∀ d, 3 ≤ d → d < 3 → d % 2 = 1 → d * d ≤ 2 * x + 1 → ¬ (d ∣ 2 * x + 1) := by
    intro x hx hb0
    rw [hm0_bit] at hb0
    exact ⟨(decide_eq_true_eq.mp hb0).1, fun d h1 h2 => by omega⟩
  have hloop := (sieveLoop_inv full hfull_bit 706 0 (full - 1) hbase_pr hbase_inv).2
  have hb' : (sieveLoop full 0 706 (full - 1)).testBit i = true := by
    simpa [oddPrimeMask, full, hfull_eq] using hb
  obtain ⟨hi1, hnodvd⟩ := hloop i hi hb'
  by_contra hnotp
  set q := (2 * i + 1).minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ 2 * i + 1 := Nat.minFac_dvd _
  have hqsq : q * q ≤ 2 * i + 1 := by
    have := Nat.minFac_sq_le_self (by omega : 0 < 2 * i + 1) hnotp
    nlinarith
  have hqodd : q % 2 = 1 := by
    rcases hqp.eq_two_or_odd with h2 | hodd
    · rw [h2] at hqdvd
      omega
    · exact hodd
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  have hqlt : q < 2 * (0 + 706) + 3 := by
    have : 2 * i + 1 < 2000000 := by unfold LIM at hi; omega
    nlinarith
  exact hnodvd q hq3 hqlt hqodd hqsq hqdvd

-- Soundness of covLoop and survMaskFromList
private theorem covLoop_testBit_true (P : ℕ) :
    ∀ l cov k, (covLoop P l cov).testBit k = true →
      cov.testBit k = true ∨ ∃ s ∈ l, ((P >>> (s * s - 1)) <<< (2 * (s * s - 1) + 1)).testBit k = true := by
  intro l
  induction l with
  | nil => intro cov k hk; exact Or.inl hk
  | cons s rest ih =>
    intro cov k hk
    have hstep_eq : covLoop P (s :: rest) cov = covLoop P rest (covStep P cov s) := by
      simp only [covLoop]
      cases h : covStep P cov s <;> rfl
    rw [hstep_eq] at hk
    rcases ih (covStep P cov s) k hk with h1 | ⟨s', hs', h2⟩
    · simp only [covStep, Nat.testBit_or] at h1
      rcases Bool.or_eq_true _ _ |>.mp h1 with hcov | hbit
      · exact Or.inl hcov
      · exact Or.inr ⟨s, List.mem_cons_self .., hbit⟩
    · exact Or.inr ⟨s', List.mem_cons_of_mem s hs', h2⟩

private theorem survMaskFromList_testBit_true :
    ∀ l acc k, (survMaskFromList l acc).testBit k = true →
      acc.testBit k = true ∨ ∃ m ∈ l, m / 2 = k := by
  intro l
  induction l with
  | nil => intro acc k hk; exact Or.inl hk
  | cons m rest ih =>
    intro acc k hk
    have hstep_eq : survMaskFromList (m :: rest) acc = survMaskFromList rest (acc ||| (1 <<< (m / 2))) := by
      simp only [survMaskFromList]
      cases h : acc ||| (1 <<< (m / 2)) <;> rfl
    rw [hstep_eq] at hk
    rcases ih (acc ||| (1 <<< (m / 2))) k hk with h1 | ⟨m', hm', h2⟩
    · rw [Nat.testBit_or] at h1
      rcases Bool.or_eq_true _ _ |>.mp h1 with hacc | hbit
      · exact Or.inl hacc
      · rw [Nat.testBit_shiftLeft] at hbit
        have hge : m / 2 ≤ k := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hbit).1
        have h1b : (1 : ℕ).testBit (k - m / 2) = true := (Bool.and_eq_true _ _ |>.mp hbit).2
        have hzero : k - m / 2 = 0 := by
          cases hd : k - m / 2 with
          | zero => rfl
          | succ t => simp [hd, Nat.testBit_succ] at h1b
        exact Or.inr ⟨m, List.mem_cons_self .., by omega⟩
    · exact Or.inr ⟨m', List.mem_cons_of_mem m hm', h2⟩

private theorem zmod_witness (m z p : ℕ)
    (hcop : Nat.gcd z (m + 1) = 1)
    (hp_lt : p < m + 1)
    (hge : m ≤ 2 * p)
    (hcong : (2 * z * z + p) % (m + 1) = 0)
    (hp_prime : p.Prime)
    (hmp_prime : (m - p).Prime) :
    ∃ u : (ZMod (m + 1))ˣ,
      let q := (-(2 * (u : ZMod (m + 1)) ^ 2)).val
      q.Prime ∧ (m - q).Prime ∧ m ≤ 2 * q := by
  have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  refine ⟨ZMod.unitOfCoprime z hcop, ?_⟩
  have hcoe : ((ZMod.unitOfCoprime z hcop : (ZMod (m + 1))ˣ) : ZMod (m + 1)) = (z : ZMod (m + 1)) :=
    ZMod.coe_unitOfCoprime z hcop
  have hneg : -(2 * (z : ZMod (m + 1)) ^ 2) = (p : ZMod (m + 1)) := by
    have hdvd : (m + 1) ∣ (2 * z * z + p) := Nat.dvd_of_mod_eq_zero hcong
    have hzero : ((2 * z * z + p : ℕ) : ZMod (m + 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hzero
    have hsum : 2 * (z : ZMod (m + 1)) ^ 2 + (p : ZMod (m + 1)) = 0 := by
      simpa [sq, mul_assoc] using hzero
    calc -(2 * (z : ZMod (m + 1)) ^ 2)
        = -(2 * (z : ZMod (m + 1)) ^ 2) + (2 * (z : ZMod (m + 1)) ^ 2 + (p : ZMod (m + 1))) := by
            rw [hsum, add_zero]
      _ = (p : ZMod (m + 1)) := by ring
  have hval : (-(2 * ((ZMod.unitOfCoprime z hcop : (ZMod (m + 1))ˣ) : ZMod (m + 1)) ^ 2)).val = p := by
    rw [hcoe, hneg, ZMod.val_natCast, Nat.mod_eq_of_lt hp_lt]
  simpa only [hval] using ⟨hp_prime, hmp_prime, hge⟩

end OMA.P_OeisA191004_conjecture_3_R1_H2_R1_H1

open OMA.P_OeisA191004_conjecture_3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA191004_conjecture_3_R1_H2_R1.H1 := by
  have hv := verify_ok
  cases hP : oddPrimeMask with
  | zero => simp [verifyWith, hP] at hv
  | succ p1 =>
    simp only [verifyWith, hP] at hv
    set P := p1 + 1
    have hP_eq : P = oddPrimeMask := hP.symm
    have hsound : ∀ i < LIM, P.testBit i = true → (2 * i + 1).Prime := by
      intro i hi hb
      exact oddPrimeMask_sound i hi (hP_eq ▸ hb)
    have hsplit1 :
        checkQs P qsList = true ∧
        checkHalfPrimes P halfPrimesList = true ∧
        checkPrimePows P primePowsList = true ∧
        checkZWits P zWitsList = true ∧
        (match covLoop P qsList 0 with
         | 0 => false
         | c1 + 1 =>
           match allSurvMask with
           | 0 => false
           | s1 + 1 =>
             match targetMask with
             | 0 => false
             | t1 + 1 => ((((c1 + 1) ||| (s1 + 1)) &&& (t1 + 1)) == (t1 + 1))) = true := by
      simpa [Bool.and_eq_true, and_assoc] using hv
    obtain ⟨hqs, hhalf, hpp, hzw, hmask⟩ := hsplit1
    have hcov_eq : ((covLoop P qsList 0 ||| allSurvMask) &&& targetMask) = targetMask := by
      cases hc : covLoop P qsList 0 with
      | zero => simp [hc] at hmask
      | succ c1 =>
        cases hs : allSurvMask with
        | zero => simp [hc, hs] at hmask
        | succ s1 =>
          cases ht : targetMask with
          | zero => simp [hc, hs, ht] at hmask
          | succ t1 =>
            simp [hc, hs, ht] at hmask
            exact hmask
    intro m hm_lo hm_hi hm_even hpow hdiag hsmall _hnorm
    set k := m / 2
    have hm_eq : m = 2 * k := by
      obtain ⟨t, ht⟩ := hm_even
      omega
    have hk_lo : 50001 ≤ k := by omega
    have hk_hi : k ≤ LIM := by unfold LIM; omega
    have htm_bit : targetMask.testBit k = true := by
      unfold targetMask
      rw [Nat.testBit_xor, testBit_pow_two_sub_one, testBit_pow_two_sub_one]
      have h1 : k < LIM + 1 := by omega
      have h2 : ¬ (k < 50001) := by omega
      simp [h1, h2]
    have hcov_bit : (covLoop P qsList 0 ||| allSurvMask).testBit k = true := by
      have := congrArg (fun x => x.testBit k) hcov_eq
      rw [Nat.testBit_and, htm_bit, Bool.and_true] at this
      exact this
    rw [Nat.testBit_or] at hcov_bit
    rcases Bool.or_eq_true _ _ |>.mp hcov_bit with hcov | hsurv
    · -- Covered by some q = 2*s^2 - 1 in qsList
      rcases covLoop_testBit_true P qsList 0 k hcov with h0 | ⟨s, hs_mem, hbit⟩
      · simp at h0
      · have hs_ok := List.all_eq_true.mp hqs s hs_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_ok
        obtain ⟨⟨hs_ge, hr_lt⟩, hP_r⟩ := hs_ok
        set r := s * s - 1
        set q := 2 * r + 1
        have hq_prime : q.Prime := hsound r hr_lt hP_r
        rw [Nat.testBit_shiftLeft] at hbit
        have hq_le_k : q ≤ k := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hbit).1
        have hshift_r : (P >>> r).testBit (k - q) = true := (Bool.and_eq_true _ _ |>.mp hbit).2
        rw [Nat.testBit_shiftRight] at hshift_r
        have hidx_lt : r + (k - q) < LIM := by omega
        have hmq_prime : (m - q).Prime := by
          have h2eq : 2 * (r + (k - q)) + 1 = m - q := by omega
          exact h2eq ▸ hsound (r + (k - q)) hidx_lt hshift_r
        have hq_eq : q + 1 = 2 * s ^ 2 := by
          have h1 : 1 ≤ s * s := by nlinarith
          have h2 : s ^ 2 = s * s := sq s
          dsimp only [q, r]
          omega
        exact absurd hmq_prime (hsmall q s hq_prime (by omega) hq_eq)
    · -- In allSurvMask
      rcases survMaskFromList_testBit_true _ 0 k hsurv with h0 | ⟨m', hm'_mem, hdiv_eq⟩
      · simp at h0
      · simp only [List.mem_append, List.mem_map] at hm'_mem
        rcases hm'_mem with (hm_hp | ⟨⟨m1, r, e⟩, hmem_pp, hm1_eq⟩) | ⟨⟨m1, z, p⟩, hmem_zw, hm1_eq⟩
        · have hok := List.all_eq_true.mp hhalf m' hm_hp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨hmod4, hlt⟩, hbit⟩ := hok
          have hm'_eq : m' = m := by omega
          rw [hm'_eq] at hmod4 hlt hbit
          have h2eq : 2 * (m / 4) + 1 = m / 2 := by omega
          have hmp : (m / 2).Prime := h2eq ▸ hsound (m / 4) hlt hbit
          exact absurd hmp hdiag
        · simp only at hm1_eq
          subst hm1_eq
          have hok := List.all_eq_true.mp hpp (m1, r, e) hmem_pp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨⟨hr_odd, hr_lt⟩, hP_r⟩, hpow_eq⟩ := hok
          have hm1_even : m1 % 2 = 0 := by
            have : r ^ (e + 1) % 2 = 1 := by
              rw [Nat.pow_mod, hr_odd, one_pow]; rfl
            omega
          have hm1_eq_m : m1 = m := by omega
          rw [hm1_eq_m] at hpow_eq
          have hr_prime : r.Prime := by
            have h2eq : 2 * (r / 2) + 1 = r := by omega
            exact h2eq ▸ hsound (r / 2) hr_lt hP_r
          exact absurd ⟨r, e, hr_prime, hpow_eq⟩ hpow
        · simp only at hm1_eq
          subst hm1_eq
          have hok := List.all_eq_true.mp hzw (m1, z, p) hmem_zw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcop, hp_lt⟩, hge⟩, hcong⟩, hp_odd⟩, hp_lt_lim⟩, hP_p⟩, hmp_odd⟩, hmp_lt_lim⟩, hP_mp⟩ := hok
          have hm1_even : m1 % 2 = 0 := by omega
          have hm1_eq_m : m1 = m := by omega
          rw [hm1_eq_m] at hcop hp_lt hge hcong hmp_odd hmp_lt_lim hP_mp
          have hp_prime : p.Prime := by
            have h2eq : 2 * (p / 2) + 1 = p := by omega
            exact h2eq ▸ hsound (p / 2) hp_lt_lim hP_p
          have hmp_prime : (m - p).Prime := by
            have h2eq : 2 * ((m - p) / 2) + 1 = m - p := by omega
            exact h2eq ▸ hsound ((m - p) / 2) hmp_lt_lim hP_mp
          exact zmod_witness m z p hcop hp_lt hge hcong hp_prime hmp_prime
