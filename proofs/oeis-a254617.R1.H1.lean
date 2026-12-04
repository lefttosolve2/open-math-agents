import OMAReductions.R_oeis_a254617_R1

-- Step oeis-a254617.R1.H1: hypothesis H1 of reduction oeis-a254617.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a254617_R1_H1

open OMA.S_oeis_a254617

private def fx (x : ℕ) : ℕ := x * (x + 1) / 2
private def fy (y : ℕ) : ℕ := y * (3 * y + 1) / 2
private def fz (z : ℕ) : ℕ := z * (3 * z - 1) / 2

private lemma fx_strictMono : StrictMono fx := by
  apply strictMono_nat_of_lt_succ
  intro x
  dsimp [fx]
  have h : (x + 1) * (x + 1 + 1) ≥ x * (x + 1) + 2 := by nlinarith
  omega

private lemma fy_strictMono : StrictMono fy := by
  apply strictMono_nat_of_lt_succ
  intro y
  dsimp [fy]
  have : (y + 1) * (3 * (y + 1) + 1) ≥ y * (3 * y + 1) + 2 := by nlinarith
  omega

private lemma fz_strictMono : StrictMono fz := by
  apply strictMono_nat_of_lt_succ
  intro z
  rcases z with _ | z
  · decide
  · dsimp [fz]
    have h1 : 3 * (z + 1 + 1) - 1 = 3 * z + 5 := by omega
    have h2 : 3 * (z + 1) - 1 = 3 * z + 2 := by omega
    rw [h1, h2]
    have h : (z + 1 + 1) * (3 * z + 5) ≥ (z + 1) * (3 * z + 2) + 2 := by nlinarith
    omega

private lemma x_le_fx (x : ℕ) : x ≤ fx x := by
  rcases x with _ | _ | x
  · decide
  · decide
  · dsimp [fx]
    have h : 2 * (x + 1 + 1) ≤ (x + 1 + 1) * (x + 1 + 1 + 1) := by nlinarith
    omega

private lemma y_le_fy (y : ℕ) : y ≤ fy y := by
  rcases y with _ | y
  · decide
  · dsimp [fy]
    have : 2 * (y + 1) ≤ (y + 1) * (3 * (y + 1) + 1) := by nlinarith
    omega

private lemma z_le_fz (z : ℕ) : z ≤ fz z := by
  rcases z with _ | _ | z
  · decide
  · decide
  · dsimp [fz]
    have h1 : 3 * (z + 1 + 1) - 1 = 3 * z + 5 := by omega
    rw [h1]
    have h : 2 * (z + 1 + 1) ≤ (z + 1 + 1) * (3 * z + 5) := by nlinarith
    omega

private def countPairs (rem : ℕ) (ys zs : List ℕ) : ℕ :=
  (ys.map (fun a => zs.countP (fun b => a + b == rem))).sum

private def twoPtrAux (rem : ℕ) (yv : ℕ) (goYs : List ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | zv :: zs =>
    if yv + zv < rem then goYs (zv :: zs)
    else if rem < yv + zv then twoPtrAux rem yv goYs zs
    else 1 + goYs zs

private def twoPtr (rem : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | yv :: ys, zs => twoPtrAux rem yv (twoPtr rem ys) zs

private lemma countP_eq_zero_of_all_ne {α : Type*} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.countP_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma countPairs_cons_right_zero (rem : ℕ) (ys : List ℕ) (zv : ℕ) (zs : List ℕ)
    (h : ∀ a ∈ ys, a + zv ≠ rem) :
    countPairs rem ys (zv :: zs) = countPairs rem ys zs := by
  unfold countPairs
  congr 1
  apply List.map_congr_left
  intro a ha
  simp [List.countP_cons, h a ha]

private lemma twoPtrAux_eq_countPairs (rem yv : ℕ) (ys : List ℕ) (goYs : List ℕ → ℕ)
    (hy_lt : ∀ a ∈ ys, yv < a)
    (hgo : ∀ zs, zs.Pairwise (· > ·) → goYs zs = countPairs rem ys zs) :
    ∀ zs, zs.Pairwise (· > ·) → twoPtrAux rem yv goYs zs = countPairs rem (yv :: ys) zs
  | [], _ => by
    simp only [twoPtrAux, countPairs, List.countP_nil]
    have h0 : ∀ l : List ℕ, (l.map (fun _ => 0)).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    exact (h0 (yv :: ys)).symm
  | zv :: zs, hzs => by
    rw [List.pairwise_cons] at hzs
    obtain ⟨hz_gt, hzs'⟩ := hzs
    unfold twoPtrAux
    split_ifs with hlt hgt
    · rw [hgo (zv :: zs) (List.pairwise_cons.mpr ⟨hz_gt, hzs'⟩)]
      unfold countPairs
      simp only [List.map_cons, List.sum_cons]
      have hz0 : (zv :: zs).countP (fun b => yv + b == rem) = 0 := by
        apply countP_eq_zero_of_all_ne
        intro b hb
        simp only [beq_eq_false_iff_ne, ne_eq]
        rcases List.mem_cons.mp hb with rfl | hbt
        · omega
        · have := hz_gt b hbt; omega
      omega
    · rw [twoPtrAux_eq_countPairs rem yv ys goYs hy_lt hgo zs hzs']
      exact (countPairs_cons_right_zero rem (yv :: ys) zv zs (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | hat
        · omega
        · have := hy_lt a hat; omega)).symm
    · have heq : yv + zv = rem := by omega
      rw [hgo zs hzs']
      have htail : countPairs rem ys (zv :: zs) = countPairs rem ys zs :=
        countPairs_cons_right_zero rem ys zv zs (fun a ha => by
          have := hy_lt a ha; omega)
      have h1 : countPairs rem (yv :: ys) (zv :: zs) =
          (zv :: zs).countP (fun b => yv + b == rem) + countPairs rem ys (zv :: zs) := by
        simp [countPairs]
      rw [h1, htail, List.countP_cons, heq, beq_self_eq_true, if_pos rfl]
      have hz0 : zs.countP (fun b => yv + b == rem) = 0 := by
        apply countP_eq_zero_of_all_ne
        intro b hb
        simp only [beq_eq_false_iff_ne, ne_eq]
        have := hz_gt b hb; omega
      omega

private lemma twoPtr_eq_countPairs (rem : ℕ) :
    ∀ (ys zs : List ℕ), ys.Pairwise (· < ·) → zs.Pairwise (· > ·) →
      twoPtr rem ys zs = countPairs rem ys zs
  | [], zs, _, _ => by simp [twoPtr, countPairs]
  | yv :: ys, zs, hys, hzs => by
    rw [List.pairwise_cons] at hys
    exact twoPtrAux_eq_countPairs rem yv ys (twoPtr rem ys) hys.1
      (fun zs' hzs' => twoPtr_eq_countPairs rem ys zs' hys.2 hzs') zs hzs

private def xsAll : List ℕ := [0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3240, 3321, 3403, 3486, 3570, 3655, 3741, 3828, 3916, 4005, 4095, 4186, 4278, 4371, 4465, 4560, 4656, 4753, 4851, 4950, 5050, 5151, 5253, 5356, 5460, 5565]
private def ysAll : List ℕ := [0, 2, 7, 15, 26, 40, 57, 77, 100, 126, 155, 187, 222, 260, 301, 345, 392, 442, 495, 551, 610, 672, 737, 805, 876, 950, 1027, 1107, 1190, 1276, 1365, 1457, 1552, 1650, 1751, 1855, 1962, 2072, 2185, 2301, 2420, 2542, 2667, 2795, 2926, 3060, 3197, 3337, 3480, 3626, 3775, 3927, 4082, 4240, 4401, 4565, 4732, 4902, 5075, 5251, 5430, 5612]
private def zsAll : List ℕ := [0, 1, 5, 12, 22, 35, 51, 70, 92, 117, 145, 176, 210, 247, 287, 330, 376, 425, 477, 532, 590, 651, 715, 782, 852, 925, 1001, 1080, 1162, 1247, 1335, 1426, 1520, 1617, 1717, 1820, 1926, 2035, 2147, 2262, 2380, 2501, 2625, 2752, 2882, 3015, 3151, 3290, 3432, 3577, 3725, 3876, 4030, 4187, 4347, 4510, 4676, 4845, 5017, 5192, 5370, 5551]

private lemma xsAll_eq : xsAll = (List.range 106).map fx := by decide
private lemma ysAll_eq : ysAll = (List.range 62).map fy := by decide
private lemma zsAll_eq : zsAll = (List.range 62).map fz := by decide

private lemma list_map_range_pairwise {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) :
    ((List.range n).map f).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range).imp (fun h => hf h)

private lemma takeWhile_le_pairwise {l : List ℕ} (hl : l.Pairwise (· < ·)) (m : ℕ) :
    (l.takeWhile (· ≤ m)).Pairwise (· < ·) :=
  hl.sublist (List.takeWhile_prefix _).sublist

private lemma mem_takeWhile_le {l : List ℕ} (hl : l.Pairwise (· < ·)) (m : ℕ) :
    ∀ {a}, a ∈ l → a ≤ m → a ∈ l.takeWhile (· ≤ m) := by
  induction l with
  | nil => intro a ha; cases ha
  | cons h t ih =>
    rw [List.pairwise_cons] at hl
    intro a ha ham
    by_cases hh : h ≤ m
    · rw [List.takeWhile_cons_of_pos (by simpa using hh)]
      rcases List.mem_cons.mp ha with rfl | hat
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem h (ih hl.2 hat ham)
    · rcases List.mem_cons.mp ha with rfl | hat
      · exact absurd ham hh
      · have := hl.1 a hat; omega

private lemma countP_takeWhile_eq (l : List ℕ) (hl : l.Pairwise (· < ·)) (m a rem : ℕ)
    (hrem : rem ≤ m) :
    (l.takeWhile (· ≤ m)).countP (fun b => a + b == rem) =
      l.countP (fun b => a + b == rem) := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hh : h ≤ m
    · rw [List.takeWhile_cons_of_pos (by simpa using hh), List.countP_cons, List.countP_cons,
        ih hl.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hh), List.countP_nil]
      symm
      apply countP_eq_zero_of_all_ne
      intro b hb
      simp only [beq_eq_false_iff_ne, ne_eq]
      rcases List.mem_cons.mp hb with rfl | hbt
      · omega
      · have := hl.1 b hbt; omega

private lemma countPairs_takeWhile_eq (ys zs : List ℕ)
    (hys : ys.Pairwise (· < ·)) (hzs : zs.Pairwise (· < ·))
    (m rem : ℕ) (hrem : rem ≤ m) :
    countPairs rem (ys.takeWhile (· ≤ m)) ((zs.takeWhile (· ≤ m)).reverse) =
      countPairs rem ys zs := by
  have hrev : ∀ a, ((zs.takeWhile (· ≤ m)).reverse).countP (fun b => a + b == rem) =
      zs.countP (fun b => a + b == rem) := by
    intro a
    rw [List.countP_reverse]
    exact countP_takeWhile_eq zs hzs m a rem hrem
  unfold countPairs
  have h1 : ((ys.takeWhile (· ≤ m)).map
      (fun a => ((zs.takeWhile (· ≤ m)).reverse).countP (fun b => a + b == rem))).sum =
      ((ys.takeWhile (· ≤ m)).map (fun a => zs.countP (fun b => a + b == rem))).sum := by
    congr 1; apply List.map_congr_left; intro a _; exact hrev a
  rw [h1]
  clear h1 hrev
  induction ys with
  | nil => rfl
  | cons h t ih =>
    rw [List.pairwise_cons] at hys
    by_cases hh : h ≤ m
    · rw [List.takeWhile_cons_of_pos (by simpa using hh), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih hys.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hh), List.map_nil, List.sum_nil]
      symm
      have hall0 : ∀ a ∈ h :: t, zs.countP (fun b => a + b == rem) = 0 := by
        intro a ha
        apply countP_eq_zero_of_all_ne
        intro b _
        simp only [beq_eq_false_iff_ne, ne_eq]
        rcases List.mem_cons.mp ha with rfl | hat
        · omega
        · have := hys.1 a hat; omega
      have hlist : ∀ l : List ℕ, (∀ a ∈ l, zs.countP (fun b => a + b == rem) = 0) →
          (l.map (fun a => zs.countP (fun b => a + b == rem))).sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ihx => simp [hl x List.mem_cons_self, ihx (fun u hu => hl u (List.mem_cons_of_mem x hu))]
      exact hlist (h :: t) hall0

private def countWaysB (m : ℕ) : ℕ :=
  let ys := ysAll.takeWhile (· ≤ m)
  let zs := (zsAll.takeWhile (· ≤ m)).reverse
  ((xsAll.takeWhile (· ≤ m)).map (fun xv => twoPtr (m - xv) ys zs)).sum

private lemma list_countP_eq_finset_sum (l : List ℕ) (p : ℕ → Prop) [DecidablePred p] :
    l.countP (fun x => decide (p x)) = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : p a <;> simp [h] <;> omega

private lemma sum_range_map (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma sum_takeWhile_le_eq (l : List ℕ) (hl : l.Pairwise (· < ·)) (m : ℕ) (f : ℕ → ℕ) :
    ((l.takeWhile (· ≤ m)).map f).sum = (l.map (fun a => if a ≤ m then f a else 0)).sum := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hh : h ≤ m
    · rw [List.takeWhile_cons_of_pos (by simpa using hh), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, if_pos hh, ih hl.2]
    · rw [List.takeWhile_cons_of_neg (by simpa using hh), List.map_nil, List.sum_nil]
      symm
      have hall0 : ∀ a ∈ h :: t, (if a ≤ m then f a else 0) = 0 := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hat
        · simp [hh]
        · have := hl.1 a hat; rw [if_neg (by omega)]
      have hlist : ∀ l' : List ℕ,
          (∀ a ∈ l', (if a ≤ m then f a else 0) = 0) →
          (l'.map (fun a => if a ≤ m then f a else 0)).sum = 0 := by
        intro l' hl'
        induction l' with
        | nil => rfl
        | cons x xs ihx => simp [hl' x List.mem_cons_self, ihx (fun u hu => hl' u (List.mem_cons_of_mem x hu))]
      exact hlist (h :: t) hall0

private lemma countWaysB_eq_card (m : ℕ) :
    countWaysB m =
      ((Finset.range 106 ×ˢ Finset.range 62 ×ˢ Finset.range 62).filter
        (fun t => fx t.1 + fy t.2.1 + fz t.2.2 = m)).card := by
  have hxs : xsAll.Pairwise (· < ·) := xsAll_eq ▸ list_map_range_pairwise fx_strictMono 106
  have hys : ysAll.Pairwise (· < ·) := ysAll_eq ▸ list_map_range_pairwise fy_strictMono 62
  have hzs : zsAll.Pairwise (· < ·) := zsAll_eq ▸ list_map_range_pairwise fz_strictMono 62
  have hstep1 : countWaysB m =
      (xsAll.map (fun xv => if xv ≤ m then countPairs (m - xv) ysAll zsAll else 0)).sum := by
    dsimp only [countWaysB]
    have htw : ∀ xv ∈ xsAll.takeWhile (· ≤ m),
        twoPtr (m - xv) (ysAll.takeWhile (· ≤ m)) ((zsAll.takeWhile (· ≤ m)).reverse) =
          countPairs (m - xv) ysAll zsAll := by
      intro xv _
      rw [twoPtr_eq_countPairs _ _ _ (takeWhile_le_pairwise hys m)
        (List.pairwise_reverse.mpr (takeWhile_le_pairwise hzs m))]
      exact countPairs_takeWhile_eq ysAll zsAll hys hzs m (m - xv) (Nat.sub_le m xv)
    rw [List.map_congr_left htw]
    exact sum_takeWhile_le_eq xsAll hxs m (fun xv => countPairs (m - xv) ysAll zsAll)
  rw [hstep1]
  rw [Finset.card_filter]
  simp_rw [Finset.sum_product]
  rw [xsAll_eq, ysAll_eq, zsAll_eq]
  simp only [List.map_map, Function.comp_def]
  rw [sum_range_map]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hxm : fx x ≤ m
  · rw [if_pos hxm]
    unfold countPairs
    simp only [List.map_map, Function.comp_def]
    rw [sum_range_map]
    apply Finset.sum_congr rfl
    intro y _
    rw [List.countP_map]
    have hc : (List.range 62).countP ((fun b => fy y + b == m - fx x) ∘ fz) =
        ((List.range 62).map (fun z => if fy y + fz z = m - fx x then 1 else 0)).sum := by
      have h1 := list_countP_eq_finset_sum (List.range 62) (fun z => fy y + fz z = m - fx x)
      convert h1 using 2
      funext z
      rfl
    rw [hc, sum_range_map]
    apply Finset.sum_congr rfl
    intro z _
    have hiff : (fy y + fz z = m - fx x) ↔ (fx x + fy y + fz z = m) := by omega
    exact if_congr hiff rfl rfl
  · rw [if_neg hxm]
    symm
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (by omega)]

private lemma r_eq_card (m : ℕ) (hm : m ≤ 5662) :
    r m =
      ((Finset.range 106 ×ˢ Finset.range 62 ×ˢ Finset.range 62).filter
        (fun t => fx t.1 + fy t.2.1 + fz t.2.2 = m)).card := by
  unfold r
  apply congrArg Finset.card
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, heq⟩
    have hx : x < 106 := fx_strictMono.lt_iff_lt.mp (by
      have h1 : fx x ≤ m := by dsimp [fx] at *; omega
      have h2 : 5662 < fx 106 := by decide
      omega)
    have hy : y < 62 := fy_strictMono.lt_iff_lt.mp (by
      have h1 : fy y ≤ m := by dsimp [fy] at *; omega
      have h2 : 5662 < fy 62 := by decide
      omega)
    have hz : z < 62 := fz_strictMono.lt_iff_lt.mp (by
      have h1 : fz z ≤ m := by dsimp [fz] at *; omega
      have h2 : 5662 < fz 62 := by decide
      omega)
    exact ⟨⟨hx, hy, hz⟩, by dsimp [fx, fy, fz]; exact heq⟩
  · rintro ⟨_, heq⟩
    have hx : x < m + 1 := by
      have hle := x_le_fx x
      omega
    have hy : y < m + 1 := by
      have hle := y_le_fy y
      omega
    have hz : z < m + 1 := by
      have hle := z_le_fz z
      omega
    exact ⟨⟨hx, hy, hz⟩, by dsimp [fx, fy, fz] at heq; exact heq⟩

private def witnessM : List ℕ := [0, 49, 1, 3, 20, 8, 15, 30, 22, 58, 48, 93, 78, 92, 148, 113, 127, 155, 198, 197, 323, 268, 272, 288, 345, 358, 338, 555, 568, 443, 498, 612, 547, 653, 730, 708, 687, 722, 778, 1002, 897, 1107, 1030, 1112, 1205, 1535, 1343, 1458, 1093, 1203, 1588, 1548, 1822, 1623, 2162, 2208, 1577, 1497, 1948, 2228, 2473, 2207, 2193, 2302, 2017, 2283, 2087, 2542, 2708, 2438, 2512, 3282, 3733, 3348, 2967, 3417, 2988, 3018, 3257, 4005, 3513, 3732, 3373, 3473, 4357, 3667, 4223, 4192, 5228, 4122, 4397, 4318, 4682, 4747, 5438, 5088, 5097, 4943, 5662, 5237, 5077]

private def checkOne (n : ℕ) : Bool :=
  let m := witnessM.getD n 0
  0 < m && m ≤ 5662 && countWaysB m == n

private def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => checkOne (lo + i))

private lemma checkChunk0 : checkRange 1 10 = true := by decide +kernel
private lemma checkChunk1 : checkRange 11 10 = true := by decide +kernel
private lemma checkChunk2 : checkRange 21 10 = true := by decide +kernel
private lemma checkChunk3 : checkRange 31 10 = true := by decide +kernel
private lemma checkChunk4 : checkRange 41 10 = true := by decide +kernel
private lemma checkChunk5 : checkRange 51 10 = true := by decide +kernel
private lemma checkChunk6 : checkRange 61 10 = true := by decide +kernel
private lemma checkChunk7 : checkRange 71 10 = true := by decide +kernel
private lemma checkChunk8 : checkRange 81 10 = true := by decide +kernel
private lemma checkChunk9 : checkRange 91 10 = true := by decide +kernel

private lemma checkOne_true (n : ℕ) (hn0 : 0 < n) (hn100 : n ≤ 100) : checkOne n = true := by
  if h0 : n ≤ 10 then
    have := List.all_eq_true.mp checkChunk0 (n - 1) (List.mem_range.mpr (by omega))
    rwa [show 1 + (n - 1) = n by omega] at this
  else if h1 : n ≤ 20 then
    have := List.all_eq_true.mp checkChunk1 (n - 11) (List.mem_range.mpr (by omega))
    rwa [show 11 + (n - 11) = n by omega] at this
  else if h2 : n ≤ 30 then
    have := List.all_eq_true.mp checkChunk2 (n - 21) (List.mem_range.mpr (by omega))
    rwa [show 21 + (n - 21) = n by omega] at this
  else if h3 : n ≤ 40 then
    have := List.all_eq_true.mp checkChunk3 (n - 31) (List.mem_range.mpr (by omega))
    rwa [show 31 + (n - 31) = n by omega] at this
  else if h4 : n ≤ 50 then
    have := List.all_eq_true.mp checkChunk4 (n - 41) (List.mem_range.mpr (by omega))
    rwa [show 41 + (n - 41) = n by omega] at this
  else if h5 : n ≤ 60 then
    have := List.all_eq_true.mp checkChunk5 (n - 51) (List.mem_range.mpr (by omega))
    rwa [show 51 + (n - 51) = n by omega] at this
  else if h6 : n ≤ 70 then
    have := List.all_eq_true.mp checkChunk6 (n - 61) (List.mem_range.mpr (by omega))
    rwa [show 61 + (n - 61) = n by omega] at this
  else if h7 : n ≤ 80 then
    have := List.all_eq_true.mp checkChunk7 (n - 71) (List.mem_range.mpr (by omega))
    rwa [show 71 + (n - 71) = n by omega] at this
  else if h8 : n ≤ 90 then
    have := List.all_eq_true.mp checkChunk8 (n - 81) (List.mem_range.mpr (by omega))
    rwa [show 81 + (n - 81) = n by omega] at this
  else
    have := List.all_eq_true.mp checkChunk9 (n - 91) (List.mem_range.mpr (by omega))
    rwa [show 91 + (n - 91) = n by omega] at this

theorem h1 : OMA.R_oeis_a254617_R1.H1 := by
  intro n hn100 hn0
  have hck := checkOne_true n hn0 hn100
  unfold checkOne at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨hm0, hmle⟩, hcnt⟩ := hck
  refine ⟨witnessM.getD n 0, hm0, ?_⟩
  rw [r_eq_card _ hmle, ← countWaysB_eq_card]
  exact hcnt

end OMA.P_oeis_a254617_R1_H1

theorem OMA.solution : OMA.R_oeis_a254617_R1.H1 :=
  OMA.P_oeis_a254617_R1_H1.h1
