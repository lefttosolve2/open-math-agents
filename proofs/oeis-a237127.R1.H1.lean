import OMAReductions.R_oeis_a237127_R1

open OMA.S_oeis_a237127

-- A bounded primality test for this certificate. A composite below 3600 has
-- a prime factor below 60. The checker uses only small integer remainders.
private def primeTest (n : ℕ) : Bool :=
  decide (2≤n ∧ n<3600) && (List.range' 2 58).all (fun d => decide (n=d ∨ n%d≠0))

private theorem primeTest_sound {n} (h : primeTest n=true) : n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  by_contra notPrime
  have sq := Nat.minFac_sq_le_self (by omega : 0<n) notPrime
  have smaller := (Nat.not_prime_iff_minFac_lt h.1.1).mp notPrime
  have two := (Nat.minFac_prime (by omega : n≠1)).two_le
  have bound : n.minFac<60 := by
    by_contra! high
    have low := Nat.pow_le_pow_left high 2
    omega
  have mem : n.minFac ∈ List.range' 2 58 := List.mem_range'.mpr ⟨n.minFac-2,by omega,by omega⟩
  have rem := h.2 n.minFac mem
  rw [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at rem
  omega

private def factor (n : ℕ) : ℕ :=
  ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53].find? (fun p => n%p==0)).getD n

private def phiFuel : ℕ → ℕ → ℕ
  | 0, n => if n=1 then 1 else 0
  | f+1, n => if n≤1 then n else
      let p := factor n
      let m := n / p
      if n%p=0 ∧ primeTest p = true then
        (if m%p=0 then p else p-1) * phiFuel f m
      else 0

private theorem phiFuel_sound (f n : ℕ) (nz : phiFuel f n ≠ 0) : n.totient=phiFuel f n := by
  induction f generalizing n with
  | zero =>
    by_cases h : n=1 <;> simp_all [phiFuel]
  | succ f ih =>
    by_cases h : n≤1
    · interval_cases n <;> simp [phiFuel]
    · simp only [phiFuel, if_neg h] at nz ⊢
      split at nz
      next cert =>
        rw [if_pos cert]
        have hp := primeTest_sound cert.2
        have prod := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero cert.1)
        have nonzero : phiFuel f (n/factor n) ≠ 0 := by
          intro e
          simp [e] at nz
        rw [← ih _ nonzero]
        by_cases div : factor n ∣ n/factor n
        · rw [if_pos (Nat.mod_eq_zero_of_dvd div)]
          calc
            n.totient = ((factor n)*(n/factor n)).totient := congrArg Nat.totient prod.symm
            _ = _ := Nat.totient_mul_of_prime_of_dvd hp div
        · rw [if_neg (fun eq => div (Nat.dvd_of_mod_eq_zero eq))]
          calc
            n.totient = ((factor n)*(n/factor n)).totient := congrArg Nat.totient prod.symm
            _ = _ := Nat.totient_mul_of_prime_of_not_dvd hp div
      next => exact (nz rfl).elim

private def tested (k : ℕ) : Bool :=
  let v := phiFuel 12 k
  decide (0<k ∧ v≠0) && primeTest (v-1) && primeTest (v+1)

private theorem tested_sound {k} (h : tested k=true) :
    0<k ∧ (k.totient-1).Prime ∧ (k.totient+1).Prime := by
  simp only [tested,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [phiFuel_sound 12 k h.1.1.2]
  exact ⟨h.1.1.1,primeTest_sound h.1.2,primeTest_sound h.2⟩

private def group0 : List ℕ := [5, 7, 8, 9, 10, 12, 13, 14, 18, 19, 21, 26, 27, 28, 31, 36, 38, 42, 43, 49, 54, 61, 62, 73]
private def group1 : List ℕ := [77, 86, 91, 93, 95, 98, 99, 103, 109, 111, 117, 122, 124, 133, 135, 139, 146, 148, 151, 152, 154, 171, 181, 182]
private def group2 : List ℕ := [186, 189, 190, 193, 198, 199, 206, 209, 216, 217, 218, 221, 222, 228, 229, 234, 241, 252, 266, 270, 271, 278, 279, 283]
private def group3 : List ℕ := [287, 291, 297, 302, 305, 313, 324, 325, 342, 349, 357, 362, 369, 371, 378, 385, 386, 388, 395, 398, 413, 416, 418, 421]
private def group4 : List ℕ := [429, 433, 434, 442, 448, 458, 463, 465, 471, 473, 476, 477, 481, 482, 488, 495, 496, 497, 507, 511, 520, 523, 525, 531]
private def group5 : List ℕ := [539, 542, 545, 558, 560, 566, 571, 572, 574, 576, 582, 594, 601, 610, 612, 616, 619, 620, 624, 626, 628, 632, 633, 639]
private def group6 : List ℕ := [643, 650, 657, 661, 665, 671, 672, 676, 698, 700, 707, 713, 714, 720, 732, 737, 738, 741, 742, 744, 755, 770, 775, 777]
private def group7 : List ℕ := [780, 790, 792, 811, 819, 823, 826, 829, 840, 842, 844, 847, 855, 858, 859, 866, 872, 875, 883, 893, 900, 909, 924, 926]
private def group8 : List ℕ := [930, 942, 945, 946, 948, 954, 962, 973, 988, 990, 993, 994, 1014, 1021, 1022, 1023, 1033, 1036, 1046, 1050, 1051, 1062, 1063, 1064]
private def group9 : List ℕ := [1078, 1089, 1090, 1093, 1125, 1133, 1142, 1153, 1202, 1208, 1211, 1231, 1238, 1241, 1251, 1261, 1266, 1269, 1278, 1279, 1286, 1291, 1296, 1303]
private def group10 : List ℕ := [1308, 1314, 1321, 1322, 1324, 1330, 1332, 1342, 1351, 1364, 1368, 1403, 1404, 1414, 1426, 1429, 1453, 1474, 1482, 1483, 1489, 1510, 1512, 1541]
private def group11 : List ℕ := [1547, 1550, 1554, 1557, 1573, 1596, 1609, 1615, 1620, 1621, 1622, 1638, 1641, 1646, 1655, 1658, 1669, 1673, 1675, 1694, 1699, 1710, 1718, 1723]
private def group12 : List ℕ := [1731, 1737, 1750, 1766, 1771, 1786, 1789, 1793, 1812, 1818, 1865, 1873, 1879, 1883, 1887, 1890, 1897, 1933, 1946, 1951, 1961, 1983, 1986, 1989]
private def group13 : List ℕ := [1999, 2021, 2029, 2037, 2041, 2042, 2046, 2066, 2083, 2089, 2102, 2113, 2126, 2131, 2139, 2143, 2151, 2178, 2181, 2183, 2186, 2188, 2191, 2197]
private def group14 : List ℕ := [2211, 2231, 2239, 2250, 2266, 2269, 2277, 2295, 2303, 2306, 2308, 2311, 2336, 2341, 2368, 2383, 2413, 2421, 2422, 2432, 2433, 2439, 2443, 2449]
private def group15 : List ℕ := [2462, 2471, 2482, 2489, 2502, 2511, 2516, 2522, 2538, 2541, 2551, 2558, 2582, 2584, 2593, 2606, 2615, 2642, 2644, 2648, 2653, 2659, 2673, 2689]
private def group16 : List ℕ := [2701, 2702, 2713, 2716, 2731, 2737, 2765, 2771, 2791, 2803, 2806, 2811, 2813, 2817, 2852, 2858, 2901, 2906, 2908, 2912, 2920, 2948, 2951, 2960]
private def group17 : List ℕ := [2966, 2971, 2978, 2984]

private def eligible : List ℕ := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17
private def firsts : List ℕ := [5, 7, 28, 26, 27, 12, 49, 135, 10, 31, 8, 385, 9, 371, 369, 43, 182, 193, 520, 38, 77, 189, 744, 217, 395, 36, 720, 190, 994, 388, 671, 18, 19, 209, 221, 378, 14, 103]

private def unionBits (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => f x ||| unionBits f xs

private theorem union_sound (f : ℕ → ℕ) (xs : List ℕ) (n : ℕ)
    (h : (unionBits f xs).testBit n = true) : ∃ t ∈ xs, (f t).testBit n = true := by
  induction xs with
  | nil => simp [unionBits] at h
  | cons x xs ih =>
    simp only [unionBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x,by simp,h⟩
    · obtain ⟨t,ht,hm⟩ := ih h
      exact ⟨t,by simp [ht],hm⟩

private def mask : ℕ := 19067523760850168705457039793905638665571467506343286331919825280830073157424852466097444120985867387138043756085238315753575610162294322274055255628373416968276922882605384286720752665669101922702803366659772952930274210437198505121741198593198905087632434862616174719861593433603517185430727084161471396205692063684353083611123864182268251709948236581878853705264738540870718151971790399248357371865188387349513020963376347044866310211775179339365461315542498541945479086720093753917269089407418079564547290030833523047814845286290704452836625222992411289991146100033008996623425406735344602541198063936820567134069012531241336388636878111191598412026024479591390273607010747443075367044948867409586032082268181383433333053476987809829687782875223253127751850963615762833986745833530483492888219468215581292109028806139024144381322616406512845475866082011610116744012416967171240986639993848756128

set_option maxRecDepth 8192 in
private theorem mask_eq : mask = unionBits (fun t => 2^t) eligible := by decide +kernel

private theorem valid0 : group0.all tested = true := by decide +kernel
private theorem valid1 : group1.all tested = true := by decide +kernel
private theorem valid2 : group2.all tested = true := by decide +kernel
private theorem valid3 : group3.all tested = true := by decide +kernel
private theorem valid4 : group4.all tested = true := by decide +kernel
private theorem valid5 : group5.all tested = true := by decide +kernel
private theorem valid6 : group6.all tested = true := by decide +kernel
private theorem valid7 : group7.all tested = true := by decide +kernel
private theorem valid8 : group8.all tested = true := by decide +kernel
private theorem valid9 : group9.all tested = true := by decide +kernel
private theorem valid10 : group10.all tested = true := by decide +kernel
private theorem valid11 : group11.all tested = true := by decide +kernel
private theorem valid12 : group12.all tested = true := by decide +kernel
private theorem valid13 : group13.all tested = true := by decide +kernel
private theorem valid14 : group14.all tested = true := by decide +kernel
private theorem valid15 : group15.all tested = true := by decide +kernel
private theorem valid16 : group16.all tested = true := by decide +kernel
private theorem valid17 : group17.all tested = true := by decide +kernel

private theorem good_table : eligible.all tested = true := by
  simp only [eligible, List.all_append, valid0, valid1, valid2, valid3, valid4, valid5, valid6, valid7, valid8, valid9, valid10, valid11, valid12, valid13, valid14, valid15, valid16, valid17, Bool.and_self]

private theorem marked (M : ℕ) (xs : List ℕ)
    (hmask : M=unionBits (fun t => 2^t) xs) (facts : xs.all tested=true)
    {j} (h : M.testBit j = true) :
    0<j ∧ (j.totient-1).Prime ∧ (j.totient+1).Prime := by
  rw [hmask] at h
  obtain ⟨t,ht,hb⟩ := union_sound _ _ _ h
  by_cases eq : j=t
  · subst j
    exact tested_sound (List.all_eq_true.mp facts t ht)
  · simp [Nat.testBit_two_pow_of_ne (Ne.symm eq)] at hb

private theorem firsts_ok : firsts.all (Nat.testBit mask) = true := by decide +kernel

private def row (M k : ℕ) := (M >>> (k+1)) <<< (2*k+1)

private theorem all_bits :
    ((unionBits (row mask) firsts >>> 12) &&& (2^2989-1)) = 2^2989-1 := by decide +kernel

private theorem witness (M : ℕ) (xs : List ℕ)
    (marks : ∀ j, M.testBit j=true → 0<j ∧ (j.totient-1).Prime ∧ (j.totient+1).Prime)
    (firsts_cert : xs.all (Nat.testBit M)=true)
    (cover_cert : ((unionBits (row M) xs >>> 12) &&& (2^2989-1))=2^2989-1)
    {n : ℕ} (lo : 12 ≤ n) (hi : n ≤ 3000) :
    ∃ k m, P n k m := by
  have hr : n-12 < 2989 := by omega
  have hb := congrArg (fun z : ℕ => z.testBit (n-12)) cover_cert
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hr,Bool.and_true,
    Nat.testBit_shiftRight] at hb
  have idx : 12+(n-12)=n := by omega
  rw [idx] at hb
  obtain ⟨k,hk,hrow⟩ := union_sound (row M) xs n hb
  simp only [row,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight] at hrow
  obtain ⟨_,hb'⟩ := hrow
  have hidx : k+1+(n-(2*k+1))=n-k := by omega
  rw [hidx] at hb'
  obtain ⟨hk0,hk₁,hk₂⟩ := marks k (List.all_eq_true.mp firsts_cert k hk)
  obtain ⟨_,hm₁,hm₂⟩ := marks (n-k) hb'
  exact ⟨k,n-k,hk0,by omega,by omega,hk₁,hk₂,hm₁,hm₂⟩

theorem OMA.solution : OMA.R_oeis_a237127_R1.H1 := by
  intro n lo hi
  obtain ⟨k,m,hm⟩ := witness mask firsts (fun j => marked mask eligible mask_eq good_table (j:=j)) firsts_ok all_bits (by omega : 12≤n) hi
  unfold a
  have finite : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_le_nat n).prod (Set.finite_le_nat n)).subset
    rintro ⟨x,y⟩ hx
    obtain ⟨_,_,eq,_⟩ := hx
    exact ⟨by change x≤n; omega,by change y≤n; omega⟩
  exact (Set.ncard_pos finite).mpr ⟨(k,m),hm⟩
