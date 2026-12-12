import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1

/-!
# A217157, the 145 branch (group 3)

For n = 5m the original congruences give eight residues modulo 3276800 for m.
Only 166 of their 5000000 lifts modulo 2048000000000 remain.
All inputs n below 1024000000000000 in this branch are settled.

The sieve successively multiplies the modulus by 2 or 5. A pair (k,i)
certifies equal decimal digits i and i+1 in (5m)^k throughout the class,
with a size check to exclude leading zeros. At the final modulus 204800000000000,
we also test the least representative of each surviving class directly.
For this last test v = 0, so m % v is m itself. It suffices to handle
larger lifts of the surviving classes, grouped by their residues modulo 2048000000000.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H3_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1 (digit_eq)

private def hit (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

private def good (v a : ℕ) (w : ℕ × ℕ) : Bool :=
  let k := w.1
  let i := w.2
  let x := (5 * a) ^ k
  (x / 10 ^ i % 10 == x / 10 ^ (i + 1) % 10) &&
    decide (1 ≤ k ∧ k ≤ 15 ∧ 10 ^ (i + 2) ∣ 5 ^ k * v ∧ 10 ^ (i + 1) ≤ x)

private theorem reduce_digit (x i d : ℕ) (h : i < d) :
    x / 10 ^ i % 10 = (x % 10 ^ d) / 10 ^ i % 10 := by
  have split : 10 ^ d = 10 ^ i * 10 ^ (d - i) := by rw [← pow_add, Nat.add_sub_of_le h.le]
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem lift_digit (m v : ℕ) (w : ℕ × ℕ)
    (hw : good v (m % v) w = true) : hit m := by
  obtain ⟨k, i⟩ := w
  simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨he, hk, hu, hd, hs⟩ := hw
  have hm : m ≡ m % v [MOD v] := by simp [Nat.ModEq]
  have hc := ((hm.pow k).mul_left' (5 ^ k)).of_dvd hd
  rw [← mul_pow, ← mul_pow] at hc
  have hl : i + 1 < (Nat.digits 10 ((5 * m) ^ k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 (Nat.mod_le _ _)) k)
  refine ⟨k, hk, hu, i, hl, ?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hl,
      reduce_digit _ i (i + 2) (by omega), reduce_digit _ (i + 1) (i + 2) (by omega),
      (show (5 * m) ^ k % 10 ^ (i + 2) =
        (5 * (m % v)) ^ k % 10 ^ (i + 2) from hc),
      ← reduce_digit _ i (i + 2) (by omega), ← reduce_digit _ (i + 1) (i + 2) (by omega)]
  exact he

private def residual : List ℕ :=
  [8252916429, 25858254029, 26524263629, 44912116429, 67432654029, 91025614029,
      106153050829, 121302516429, 125841614029, 126958183629, 129827930829, 136252916429,
      149352654029, 172945614029, 181506254029, 205194330829, 224156263629, 225674330829,
      231272654029, 238481614029, 254958183629, 257827930829, 264081614029, 282684916429,
      302993614029, 323849716429, 357232116429, 377745614029, 413148250829, 428912116429,
      481961050829, 497034330829, 497564263629, 500625614029, 514557018829, 537858254029,
      538524263629, 545852916429, 548753614029, 582545614029, 582638183629, 615272654029,
      622481614029, 627970254029, 635752654029, 640258254029, 640872654029, 648081614029,
      648252916429, 660874330829, 663612916429, 684912116429, 699281614029, 705425614029,
      712552654029] ++ [712593614029, 720553050829, 733449716429, 735702516429, 737674330829, 740828250829,
      760317018829, 791612916429, 794684916429, 832770254029, 838512116429, 861449716429,
      864112116429, 878481614029, 891561050829, 896186983629, 904081614029, 906634330829,
      915926516429, 925353050829, 935170254029, 966638183629, 1009564263629, 1024872654029,
      1032252916429, 1043356263629, 1045352654029, 1049858254029, 1050524263629, 1070474330829,
      1091432654029, 1101672654029, 1101884916429, 1117449716429, 1120112116429, 1126586983629,
      1127272654029, 1145302516429, 1149841614029, 1152258254029, 1160252916429, 1169917018829,
      1173352654029, 1180930254029, 1193218254029, 1196945614029, 1207196263629, 1208506983629,
      1219363930829, 1229194330829, 1255272654029, 1274326516429, 1281827930829, 1306684916429,
      1347432654029] ++ [1401745614029, 1437148250829, 1437678183629, 1447170254029, 1452956263629, 1454474330829,
      1467281614029, 1467452916429, 1511272654029, 1519472116429, 1521034330829, 1524625614029,
      1552649716429, 1556874330829, 1561858254029, 1562524263629, 1565678183629, 1569852916429,
      1582993614029, 1606545614029, 1613672654029, 1634569716429, 1651970254029, 1664258254029,
      1680649716429, 1683926516429, 1684874330829, 1687612916429, 1723281614029, 1726364263629,
      1759702516429, 1764828250829, 1787752654029, 1815612916429, 1818684916429, 1847278183629,
      1851281614029, 1851452916429, 1856770254029, 1862556263629, 1869672654029, 1902481614029,
      1915561050829, 1920186983629, 1928081614029, 1930634330829, 1949353050829, 1966474330829,
      1975278183629, 1979452916429, 1990638183629, 2021232116429, 2023272654029, 2033564263629,
      2038563930829, 2044169716429]

-- Look up a residue in its own interval to keep the kernel computation small.
private def blocks : List (List ℕ) :=
  [ [8252916429, 25858254029, 26524263629, 44912116429],
    [67432654029, 91025614029, 106153050829, 121302516429, 125841614029, 126958183629],
    [129827930829, 136252916429, 149352654029, 172945614029, 181506254029],
    [205194330829, 224156263629, 225674330829, 231272654029, 238481614029, 254958183629],
    [257827930829, 264081614029, 282684916429, 302993614029],
    [323849716429, 357232116429, 377745614029],
    [413148250829, 428912116429],
    [481961050829, 497034330829, 497564263629, 500625614029],
    [514557018829, 537858254029, 538524263629, 545852916429, 548753614029],
    [582545614029, 582638183629, 615272654029, 622481614029, 627970254029, 635752654029],
    [640258254029, 640872654029, 648081614029, 648252916429, 660874330829, 663612916429,
      684912116429, 699281614029],
    [705425614029, 712552654029, 712593614029, 720553050829, 733449716429, 735702516429,
      737674330829, 740828250829, 760317018829],
    [791612916429, 794684916429],
    [832770254029, 838512116429, 861449716429, 864112116429, 878481614029, 891561050829],
    [896186983629, 904081614029, 906634330829, 915926516429, 925353050829, 935170254029],
    [966638183629, 1009564263629],
    [1024872654029, 1032252916429, 1043356263629, 1045352654029, 1049858254029, 1050524263629,
      1070474330829],
    [1091432654029, 1101672654029, 1101884916429, 1117449716429, 1120112116429, 1126586983629,
      1127272654029, 1145302516429, 1149841614029],
    [1152258254029, 1160252916429, 1169917018829, 1173352654029, 1180930254029, 1193218254029,
      1196945614029, 1207196263629, 1208506983629],
    [1219363930829, 1229194330829, 1255272654029, 1274326516429],
    [1281827930829, 1306684916429],
    [1347432654029, 1401745614029],
    [1437148250829, 1437678183629, 1447170254029, 1452956263629, 1454474330829, 1467281614029,
      1467452916429],
    [1511272654029, 1519472116429, 1521034330829, 1524625614029],
    [1552649716429, 1556874330829, 1561858254029, 1562524263629, 1565678183629, 1569852916429,
      1582993614029],
    [1606545614029, 1613672654029, 1634569716429, 1651970254029],
    [1664258254029, 1680649716429, 1683926516429, 1684874330829, 1687612916429, 1723281614029,
      1726364263629],
    [1759702516429, 1764828250829, 1787752654029],
    [1815612916429, 1818684916429, 1847278183629, 1851281614029, 1851452916429],
    [1856770254029, 1862556263629, 1869672654029, 1902481614029, 1915561050829],
    [1920186983629, 1928081614029, 1930634330829, 1949353050829, 1966474330829, 1975278183629,
      1979452916429],
    [1990638183629, 2021232116429, 2023272654029, 2033564263629, 2038563930829, 2044169716429] ]

private def indexed (a : ℕ) : Bool :=
  match blocks[a / 64000000000]? with
  | some l => l.contains a
  | none => false

private theorem indexed_sound (a : ℕ) (h : indexed a = true) : a ∈ residual := by
  have e : blocks.flatten = residual := by decide +kernel
  rw [← e]
  unfold indexed at h
  split at h
  · next l hl => exact List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hl, List.contains_iff_mem.mp h⟩
  · cases h

private def finalPairs : List (ℕ × ℕ) :=
  [(4, 18), (7, 74), (6, 25), (6, 23), (5, 54), (7, 25), (6, 55), (6, 39),
      (2, 22), (5, 26), (7, 65), (5, 27), (4, 52), (7, 82), (7, 89), (3, 26),
      (7, 68), (7, 23), (5, 21), (4, 54), (6, 64), (7, 26), (5, 15), (7, 60),
      (6, 32), (2, 27), (7, 90), (4, 19), (6, 75), (5, 33)]

private def check : List (ℕ × List (ℕ × ℕ)) → ℕ → ℕ → Bool
  | [], v, a =>
      decide (v = 204800000000000) && indexed (a % 2048000000000) &&
        finalPairs.any (good 0 a)
  | (p, ws) :: rest, v, a =>
      decide (0 < p) && (List.range p).all fun j =>
        let r := a + v * j
        ws.any (good (v * p) r) || check rest (v * p) r

private theorem check_sound (m : ℕ) (steps : List (ℕ × List (ℕ × ℕ))) (v : ℕ)
    (h : check steps v (m % v) = true) :
    hit m ∨ 204800000000000 ≤ m ∧ m % 2048000000000 ∈ residual := by
  induction steps generalizing v with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at h
    obtain ⟨⟨rfl, hr⟩, w, _, hw⟩ := h
    by_cases hsmall : m < 204800000000000
    · rw [Nat.mod_eq_of_lt hsmall] at hw
      exact Or.inl (lift_digit m 0 w (by simpa using hw))
    · rw [Nat.mod_mod_of_dvd _ (by decide : 2048000000000 ∣ 204800000000000)] at hr
      exact Or.inr ⟨Nat.le_of_not_gt hsmall, indexed_sound _ hr⟩
  | cons step rest ih =>
    obtain ⟨p, ws⟩ := step
    rw [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    have hz := h.2 (m / v % p) (List.mem_range.mpr (Nat.mod_lt _ h.1))
    have eq : m % v + v * (m / v % p) = m % (v * p) := by
      have hh := Nat.mod_add_div (m % (v * p)) v
      rwa [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right v p)] at hh
    simp only [eq, Bool.or_eq_true, List.any_eq_true] at hz
    rcases hz with ⟨w, _, hw⟩ | rec
    · exact Or.inl (lift_digit m (v * p) w hw)
    · exact ih _ rec

private def schedule : List (ℕ × List (ℕ × ℕ)) :=
  [ (5, [(12, 13), (9, 10), (13, 14), (11, 12), (7, 8), (14, 15)]),
    (5, [(8, 10), (1, 3), (9, 11), (4, 6), (3, 5), (2, 4), (7, 9), (13, 15), (12, 14), (11, 13)]),
    (5, [(5, 8), (4, 7), (2, 5), (8, 11), (1, 4), (6, 9), (7, 10), (9, 12), (3, 6), (11, 14), (12, 15)]),
    (5, [(5, 9), (2, 6), (3, 7), (1, 5), (4, 8), (11, 15), (9, 13), (6, 10), (8, 12), (7, 11)]),
    (5, [(1, 6), (3, 8), (4, 9), (6, 11), (5, 10), (2, 7), (8, 13), (9, 14), (10, 15), (7, 12)]),
    (2, [(11, 16), (13, 16), (15, 16), (12, 16)]),
    (5, [(2, 8), (1, 7), (4, 10), (3, 9), (5, 11), (6, 12), (9, 15), (7, 13), (8, 14), (10, 16)]),
    (2, [(12, 17), (15, 17), (11, 17), (14, 17), (13, 17)]),
    (5, [(1, 8), (3, 10), (7, 14), (4, 11), (2, 9), (6, 13), (8, 15), (9, 16), (5, 12), (10, 17)]),
    (2, [(12, 18), (11, 18), (13, 18), (14, 18), (15, 18)]),
    (5, [(2, 10), (1, 9), (4, 12), (3, 11), (8, 16), (7, 15), (10, 18), (9, 17), (5, 13), (6, 14)]),
    (2, [(11, 19), (13, 19), (12, 19), (14, 19), (15, 19)]),
    (5, [(1, 10), (2, 11), (3, 12), (4, 13), (5, 14), (7, 16), (8, 17), (6, 15), (10, 19), (9, 18)]),
    (2, [(11, 20), (12, 20), (14, 20), (13, 20), (15, 20)]) ]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem base0 : check schedule 3276800 1025229 = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem base1 : check schedule 3276800 2663629 = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem base2 : check schedule 3276800 1844429 = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem base3 : check schedule 3276800 206029 = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem base4 : check schedule 3276800 2753229 = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem base5 : check schedule 3276800 1114829 = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem base6 : check schedule 3276800 295629 = true := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem base7 : check schedule 3276800 1934029 = true := by
  decide +kernel

private theorem covered : ∀ a ∈ ([1025229, 2663629, 1844429, 206029, 2753229, 1114829, 295629, 1934029] : List ℕ),
    check schedule 3276800 a = true := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact base0
  · exact base1
  · exact base2
  · exact base3
  · exact base4
  · exact base5
  · exact base6
  · exact base7

private theorem combine (m a : ℕ) (ha : a < 3276800)
    (h : 5 * m ≡ 5 * a [MOD 1000]) (g : 5 * m ≡ 5 * a [MOD 131072]) :
    m % 3276800 = a := by
  have hh := Nat.mod_lcm h g
  rw [show Nat.lcm 1000 131072 = 5 * 3276800 by decide] at hh
  have hc : m ≡ a [MOD 3276800] := Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) hh
  exact Eq.trans (show m % 3276800 = a % 3276800 from hc) (Nat.mod_eq_of_lt ha)

private theorem initial (m : ℕ) (h : (5 * m) % 1000 = 145)
    (g : (5 * m) % 131072 ∈ ([14337, 79873, 47105, 112641, 3585, 69121, 36353, 101889] : List ℕ)) :
    m % 3276800 ∈ ([1025229, 2663629, 1844429, 206029, 2753229, 1114829, 295629, 1934029] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g ⊢
  rcases g with g | g | g | g | g | g | g | g
  · exact .inl (combine m 1025229 (by decide) h g)
  · exact .inr (.inl (combine m 2663629 (by decide) h g))
  · exact .inr (.inr (.inl (combine m 1844429 (by decide) h g)))
  · exact .inr (.inr (.inr (.inl (combine m 206029 (by decide) h g))))
  · exact .inr (.inr (.inr (.inr (.inl (combine m 2753229 (by decide) h g)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (combine m 1114829 (by decide) h g))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (combine m 295629 (by decide) h g)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (combine m 1934029 (by decide) h g)))))))

/-- All inputs below 1024000000000000 in this branch satisfy the desired bound. -/
theorem small (n : ℕ) (hn : n % 1000 = 145)
    (hr : n % 131072 ∈ ([14337, 79873, 47105, 112641, 3585, 69121, 36353, 101889] : List ℕ)) (h : n < 1024000000000000) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k) := by
  obtain ⟨m, rfl⟩ : 5 ∣ n := by omega
  exact (check_sound m schedule 3276800 (covered _ (initial m hn hr))).resolve_right
    (fun rem => by omega)

def H1 : Prop :=
  ∀ m : ℕ, 204800000000000 ≤ m → m % 2048000000000 ∈
    ([8252916429, 25858254029, 26524263629, 44912116429, 67432654029, 91025614029,
      106153050829, 121302516429, 125841614029, 126958183629, 129827930829, 136252916429,
      149352654029, 172945614029, 181506254029, 205194330829, 224156263629, 225674330829,
      231272654029, 238481614029, 254958183629, 257827930829, 264081614029, 282684916429,
      302993614029, 323849716429, 357232116429, 377745614029, 413148250829, 428912116429,
      481961050829, 497034330829, 497564263629, 500625614029, 514557018829, 537858254029,
      538524263629, 545852916429, 548753614029, 582545614029, 582638183629, 615272654029,
      622481614029, 627970254029, 635752654029, 640258254029, 640872654029, 648081614029,
      648252916429, 660874330829, 663612916429, 684912116429, 699281614029, 705425614029,
      712552654029] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

def H2 : Prop :=
  ∀ m : ℕ, 204800000000000 ≤ m → m % 2048000000000 ∈
    ([712593614029, 720553050829, 733449716429, 735702516429, 737674330829, 740828250829,
      760317018829, 791612916429, 794684916429, 832770254029, 838512116429, 861449716429,
      864112116429, 878481614029, 891561050829, 896186983629, 904081614029, 906634330829,
      915926516429, 925353050829, 935170254029, 966638183629, 1009564263629, 1024872654029,
      1032252916429, 1043356263629, 1045352654029, 1049858254029, 1050524263629, 1070474330829,
      1091432654029, 1101672654029, 1101884916429, 1117449716429, 1120112116429, 1126586983629,
      1127272654029, 1145302516429, 1149841614029, 1152258254029, 1160252916429, 1169917018829,
      1173352654029, 1180930254029, 1193218254029, 1196945614029, 1207196263629, 1208506983629,
      1219363930829, 1229194330829, 1255272654029, 1274326516429, 1281827930829, 1306684916429,
      1347432654029] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

def H3 : Prop :=
  ∀ m : ℕ, 204800000000000 ≤ m → m % 2048000000000 ∈
    ([1401745614029, 1437148250829, 1437678183629, 1447170254029, 1452956263629, 1454474330829,
      1467281614029, 1467452916429, 1511272654029, 1519472116429, 1521034330829, 1524625614029,
      1552649716429, 1556874330829, 1561858254029, 1562524263629, 1565678183629, 1569852916429,
      1582993614029, 1606545614029, 1613672654029, 1634569716429, 1651970254029, 1664258254029,
      1680649716429, 1683926516429, 1684874330829, 1687612916429, 1723281614029, 1726364263629,
      1759702516429, 1764828250829, 1787752654029, 1815612916429, 1818684916429, 1847278183629,
      1851281614029, 1851452916429, 1856770254029, 1862556263629, 1869672654029, 1902481614029,
      1915561050829, 1920186983629, 1928081614029, 1930634330829, 1949353050829, 1966474330829,
      1975278183629, 1979452916429, 1990638183629, 2021232116429, 2023272654029, 2033564263629,
      2038563930829, 2044169716429] : List ℕ) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H1_R2_H2_R1.H3 := by
  intro h₁ h₂ h₃ n _ hn hr
  obtain ⟨m, rfl⟩ : 5 ∣ n := by omega
  rcases check_sound m schedule 3276800 (covered _ (initial m hn hr)) with done | ⟨large, rem⟩
  · exact done
  · rcases List.mem_append.mp rem with l | r
    · rcases List.mem_append.mp l with l | r
      · exact h₁ m large l
      · exact h₂ m large r
    · exact h₃ m large r

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H3_R1
