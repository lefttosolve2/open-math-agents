import OMAReductions.R_oeis_a254680_R1

-- Step oeis-a254680.R1.H1: hypothesis H1 of reduction oeis-a254680.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a254680_R1_H1

open OMA.S_oeis_a254680

private def fx (x : ℕ) : ℕ := x * (x + 1) / 2
private def fy (y : ℕ) : ℕ := (2 * y) ^ 2
private def fz (z : ℕ) : ℕ := z * (3 * z + 1) / 2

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
  have h1 : (2 * (y + 1)) ^ 2 = 4 * y * y + 8 * y + 4 := by ring
  have h2 : (2 * y) ^ 2 = 4 * y * y := by ring
  omega

private lemma fz_strictMono : StrictMono fz := by
  apply strictMono_nat_of_lt_succ
  intro z
  dsimp [fz]
  have : (z + 1) * (3 * (z + 1) + 1) ≥ z * (3 * z + 1) + 2 := by nlinarith
  omega

private lemma x_le_fx (x : ℕ) : x ≤ fx x := by
  rcases x with _ | _ | x
  · decide
  · decide
  · dsimp [fx]
    have h : 2 * (x + 1 + 1) ≤ (x + 1 + 1) * (x + 1 + 1 + 1) := by nlinarith
    omega

private lemma y_le_fy (y : ℕ) : y ≤ fy y := by
  cases y <;> dsimp [fy] <;> nlinarith

private lemma z_le_fz (z : ℕ) : z ≤ fz z := by
  rcases z with _ | z
  · decide
  · dsimp [fz]
    have : 2 * (z + 1) ≤ (z + 1) * (3 * (z + 1) + 1) := by nlinarith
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

private def xsAll : List ℕ := [0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2926, 3003, 3081, 3160, 3240, 3321, 3403, 3486, 3570, 3655, 3741, 3828, 3916, 4005, 4095, 4186, 4278, 4371, 4465, 4560, 4656, 4753, 4851, 4950, 5050, 5151, 5253, 5356, 5460, 5565, 5671, 5778, 5886, 5995, 6105, 6216, 6328, 6441, 6555, 6670, 6786, 6903, 7021, 7140, 7260, 7381, 7503, 7626, 7750, 7875, 8001, 8128, 8256, 8385, 8515, 8646, 8778, 8911, 9045, 9180, 9316, 9453, 9591, 9730, 9870, 10011, 10153, 10296, 10440, 10585, 10731, 10878, 11026, 11175, 11325, 11476, 11628, 11781, 11935, 12090, 12246, 12403, 12561, 12720, 12880, 13041, 13203, 13366, 13530, 13695, 13861, 14028, 14196, 14365, 14535, 14706, 14878, 15051, 15225, 15400, 15576]
private def ysAll : List ℕ := [0, 4, 16, 36, 64, 100, 144, 196, 256, 324, 400, 484, 576, 676, 784, 900, 1024, 1156, 1296, 1444, 1600, 1764, 1936, 2116, 2304, 2500, 2704, 2916, 3136, 3364, 3600, 3844, 4096, 4356, 4624, 4900, 5184, 5476, 5776, 6084, 6400, 6724, 7056, 7396, 7744, 8100, 8464, 8836, 9216, 9604, 10000, 10404, 10816, 11236, 11664, 12100, 12544, 12996, 13456, 13924, 14400, 14884, 15376]
private def zsAll : List ℕ := [0, 2, 7, 15, 26, 40, 57, 77, 100, 126, 155, 187, 222, 260, 301, 345, 392, 442, 495, 551, 610, 672, 737, 805, 876, 950, 1027, 1107, 1190, 1276, 1365, 1457, 1552, 1650, 1751, 1855, 1962, 2072, 2185, 2301, 2420, 2542, 2667, 2795, 2926, 3060, 3197, 3337, 3480, 3626, 3775, 3927, 4082, 4240, 4401, 4565, 4732, 4902, 5075, 5251, 5430, 5612, 5797, 5985, 6176, 6370, 6567, 6767, 6970, 7176, 7385, 7597, 7812, 8030, 8251, 8475, 8702, 8932, 9165, 9401, 9640, 9882, 10127, 10375, 10626, 10880, 11137, 11397, 11660, 11926, 12195, 12467, 12742, 13020, 13301, 13585, 13872, 14162, 14455, 14751, 15050, 15352, 15657]

private lemma xsAll_eq : xsAll = (List.range 177).map fx := by decide +kernel
private lemma ysAll_eq : ysAll = (List.range 63).map fy := by decide
private lemma zsAll_eq : zsAll = (List.range 103).map fz := by decide +kernel

private lemma list_map_range_pairwise {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) :
    ((List.range n).map f).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (List.pairwise_lt_range).imp (fun h => hf h)

private lemma takeWhile_le_pairwise {l : List ℕ} (hl : l.Pairwise (· < ·)) (m : ℕ) :
    (l.takeWhile (· ≤ m)).Pairwise (· < ·) :=
  hl.sublist (List.takeWhile_prefix _).sublist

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
      ((Finset.range 177 ×ˢ Finset.range 63 ×ˢ Finset.range 103).filter
        (fun t => fx t.1 + fy t.2.1 + fz t.2.2 = m)).card := by
  have hxs : xsAll.Pairwise (· < ·) := xsAll_eq ▸ list_map_range_pairwise fx_strictMono 177
  have hys : ysAll.Pairwise (· < ·) := ysAll_eq ▸ list_map_range_pairwise fy_strictMono 63
  have hzs : zsAll.Pairwise (· < ·) := zsAll_eq ▸ list_map_range_pairwise fz_strictMono 103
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
    have hc : (List.range 103).countP ((fun b => fy y + b == m - fx x) ∘ fz) =
        ((List.range 103).map (fun z => if fy y + fz z = m - fx x then 1 else 0)).sum := by
      have h1 := list_countP_eq_finset_sum (List.range 103) (fun z => fy y + fz z = m - fx x)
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

private lemma r_eq_card (m : ℕ) (hm : m ≤ 15676) :
    r m =
      ((Finset.range 177 ×ˢ Finset.range 63 ×ˢ Finset.range 103).filter
        (fun t => fx t.1 + fy t.2.1 + fz t.2.2 = m)).card := by
  unfold r
  apply congrArg Finset.card
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨_, heq⟩
    have hx : x < 177 := fx_strictMono.lt_iff_lt.mp (by
      have h1 : fx x ≤ m := by dsimp [fx] at *; omega
      have h2 : 15676 < fx 177 := by decide
      omega)
    have hy : y < 63 := fy_strictMono.lt_iff_lt.mp (by
      have h1 : fy y ≤ m := by dsimp [fy] at *; omega
      have h2 : 15676 < fy 63 := by decide
      omega)
    have hz : z < 103 := fz_strictMono.lt_iff_lt.mp (by
      have h1 : fz z ≤ m := by dsimp [fz] at *; omega
      have h2 : 15676 < fz 103 := by decide
      omega)
    exact ⟨⟨hx, hy, hz⟩, by dsimp [fx, fy, fz]; exact heq⟩
  · rintro ⟨_, heq⟩
    have hx : x < m + 1 := by have hle := x_le_fx x; omega
    have hy : y < m + 1 := by have hle := y_le_fy y; omega
    have hz : z < m + 1 := by have hle := z_le_fz z; omega
    exact ⟨⟨hx, hy, hz⟩, by dsimp [fx, fy, fz] at heq; exact heq⟩

private def witnessM : List ℕ := [0, 1, 3, 7, 17, 21, 51, 66, 72, 157, 147, 121, 136, 246, 297, 332, 367, 402, 506, 547, 577, 677, 796, 892, 731, 926, 1216, 1116, 976, 1181, 1402, 1556, 1416, 1507, 1496, 2287, 1622, 1977, 2112, 1942, 2131, 2017, 2882, 2767, 2501, 3162, 3671, 3097, 3187, 3047, 3762, 3867, 2952, 4356, 4111, 4826, 5112, 5211, 4811, 4686, 5461, 4917, 5596, 5406, 5372, 6256, 5346, 6267, 5882, 5176, 7166, 7572, 8657, 7607, 8146, 8137, 9207, 6802, 8976, 8881, 9431, 8916, 8661, 9046, 9257, 9376, 10307, 10652, 10432, 10806, 11686, 10377, 10986, 13116, 12427, 13492, 14212, 12941, 13162, 15122, 15676]

private def checkOne (n : ℕ) : Bool :=
  let m := witnessM.getD n 0
  0 < m && m ≤ 15676 && countWaysB m == n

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

theorem h1 : OMA.R_oeis_a254680_R1.H1 := by
  intro n hn100 hn0
  have hck := checkOne_true n hn0 hn100
  unfold checkOne at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨hm0, hmle⟩, hcnt⟩ := hck
  refine ⟨witnessM.getD n 0, hm0, ?_⟩
  rw [r_eq_card _ hmle, ← countWaysB_eq_card]
  exact hcnt

end OMA.P_oeis_a254680_R1_H1

theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 :=
  OMA.P_oeis_a254680_R1_H1.h1
