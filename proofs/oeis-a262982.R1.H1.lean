import OMAReductions.R_oeis_a262982_R1

/-! Step oeis-a262982.R1.H1: the finite range `1 < n ≤ 100000` of Sun's A262982 conjecture.

Every `x ^ 4 + φ(y ^ 2)` with `x ≤ 17` and `y` from an explicit list (all `y` with
`y * φ(y) ≤ 100000`, using `φ(y ^ 2) = y * φ(y)`) is a bit of a number `B`. Shifting `B` by the
triangular numbers `z * (z + 1) / 2` for `z = 1, …, 446` and combining the shifts with `|||` and
`&&&` gives two numbers: `M1` has bit `n` when `n` has a representation with `z ≤ 446`, and `M2`
has bit `n` when `n` has two representations with different `z`. One kernel computation checks
that `M1` has every bit `2 ≤ n ≤ 100000` and `M2` every such bit outside the 15 listed values and
`3, 5, 480`; those three get explicit pairs of representations with the same `z`. The kernel only
uses `Nat` operations (`gcd`, shifts, `|||`, `&&&`, `^^^`, `^`). -/

namespace A262982Fin

open OMA.S_oeis_a262982

/-! ### Totients -/

/-- The number of `m < k` with `gcd y m = 1`, by an explicit recursor. -/
noncomputable def cop (y k : ℕ) : ℕ :=
  Nat.rec 0 (fun m ih => ih + (bif Nat.beq (Nat.gcd y m) 1 then 1 else 0)) k

private theorem cop_succ (y m : ℕ) :
    cop y (m + 1) = cop y m + (bif Nat.beq (Nat.gcd y m) 1 then 1 else 0) := rfl

private theorem bif_beq (a : ℕ) : (bif Nat.beq a 1 then 1 else 0) = if a = 1 then 1 else 0 := by
  by_cases h : a = 1
  · subst h; rfl
  · rw [if_neg h]
    have hb : Nat.beq a 1 = false := by
      cases hc : Nat.beq a 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hc) h
    rw [hb]; rfl

private theorem cop_eq (y k : ℕ) : cop y k = ((Finset.range k).filter y.Coprime).card := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [cop_succ, ih, bif_beq, Finset.range_add_one, Finset.filter_insert]
    by_cases h : Nat.gcd y m = 1
    · have hc : y.Coprime m := h
      rw [if_pos h, if_pos hc, Finset.card_insert_of_notMem (by simp)]
    · have hc : ¬ y.Coprime m := h
      rw [if_neg h, if_neg hc, Nat.add_zero]

private theorem totient_eq_cop (y : ℕ) : Nat.totient y = cop y y := by
  rw [cop_eq]; rfl

private theorem totient_sq (y : ℕ) (hy : 0 < y) : Nat.totient (y ^ 2) = y * Nat.totient y := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hpos : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  rw [sq]
  have h2 : Nat.totient y * Nat.totient (y * y) = Nat.totient y * (y * Nat.totient y) := by
    rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_left hpos h2

/-! ### Bits of shifted unions -/

/-- `orSh b l` is the `|||` of `b <<< s` over the shifts `s ∈ l`. -/
noncomputable def orSh (b : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun s _ ih => (b <<< s) ||| ih) l

private theorem orSh_cons (b s : ℕ) (l : List ℕ) : orSh b (s :: l) = (b <<< s) ||| orSh b l :=
  rfl

private theorem testBit_orSh (b : ℕ) (l : List ℕ) (n : ℕ) (h : (orSh b l).testBit n = true) :
    ∃ s ∈ l, s ≤ n ∧ b.testBit (n - s) = true := by
  induction l with
  | nil => exact absurd h (by simp [orSh])
  | cons s l ih =>
    rw [orSh_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨s, List.mem_cons_self, h.1, h.2⟩
    · obtain ⟨t, ht, h1, h2⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem _ ht, h1, h2⟩

private theorem testBit_orSh_one {l : List ℕ} {n : ℕ} (h : (orSh 1 l).testBit n = true) :
    n ∈ l := by
  obtain ⟨s, hs, hsn, h1⟩ := testBit_orSh 1 l n h
  have h2 : (2 ^ 0).testBit (n - s) = true := h1
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h2
  have : n = s := by omega
  exact this ▸ hs

/-! ### The data -/

/-- All `y` with `y * φ(y) ≤ 100000`. -/
def YS : List ℕ := [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
    73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
    96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114,
    115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
    134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
    153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171,
    172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190,
    191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209,
    210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228,
    229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247,
    248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266,
    267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285,
    286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304,
    305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 318, 319, 320, 321, 322, 323, 324,
    325, 326, 327, 328, 329, 330, 332, 333, 334, 335, 336, 338, 339, 340, 342, 344, 345, 346, 348,
    350, 351, 352, 354, 355, 356, 357, 358, 360, 362, 363, 364, 366, 368, 369, 370, 372, 374, 375,
    376, 378, 380, 381, 382, 384, 385, 386, 387, 388, 390, 392, 394, 396, 398, 399, 400, 402, 404,
    405, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 435, 436, 438,
    440, 442, 444, 446, 448, 450, 456, 460, 462, 468, 470, 474, 476, 480, 486, 490, 492, 498, 500,
    504, 510, 516, 520, 522, 528, 534, 540, 546, 552, 570, 588, 600, 630]

private theorem YS_pos : ∀ y ∈ YS, 0 < y := by decide +kernel

/-- The fourth powers `x ^ 4` with `x ≤ 17` as bits. -/
noncomputable def Bx : ℕ := orSh 1 ((List.range 18).map fun x => x ^ 4)

/-- The numbers `x ^ 4 + y * φ(y)` as bits. -/
noncomputable def B : ℕ := orSh Bx (YS.map fun y => y * cop y y)

/-- After step `k`: bits with a representation using some `z ≤ k`, and bits with two
representations using different `z`. -/
noncomputable def st (k : ℕ) : ℕ × ℕ :=
  Nat.rec (0, 0) (fun m s => (s.1 ||| (B <<< ((m + 1) * (m + 1 + 1) / 2)),
    s.2 ||| (s.1 &&& (B <<< ((m + 1) * (m + 1 + 1) / 2))))) k

private theorem st_succ (m : ℕ) : st (m + 1) =
    ((st m).1 ||| (B <<< ((m + 1) * (m + 1 + 1) / 2)),
      (st m).2 ||| ((st m).1 &&& (B <<< ((m + 1) * (m + 1 + 1) / 2)))) := rfl

/-- The exceptions: `0`, `1`, the three values with only same-`z` pairs, and the listed values. -/
def EX : List ℕ := [0, 1, 3, 5, 480, 2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135,
  25430, 90285]

noncomputable def MASK1 : ℕ := (2 ^ 100001 - 1) ^^^ orSh 1 [0, 1]

noncomputable def MASK2 : ℕ := (2 ^ 100001 - 1) ^^^ orSh 1 EX

/-! ### Soundness -/

/-- `n` has a representation with this `z`. -/
def Rep (n z : ℕ) : Prop :=
  0 < z ∧ ∃ x y, 0 < y ∧ x ^ 4 + Nat.totient (y ^ 2) + z * (z + 1) / 2 = n

private theorem B_sound (k : ℕ) (h : B.testBit k = true) :
    ∃ x y, 0 < y ∧ x ^ 4 + Nat.totient (y ^ 2) = k := by
  obtain ⟨v, hv, hvk, hb⟩ := testBit_orSh _ _ _ h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
  have hs := testBit_orSh_one hb
  obtain ⟨x, -, hx⟩ := List.mem_map.mp hs
  have hy0 : 0 < y := YS_pos y hy
  refine ⟨x, y, hy0, ?_⟩
  rw [totient_sq y hy0, totient_eq_cop]
  omega

private theorem shift_sound (m n : ℕ)
    (h : (B <<< ((m + 1) * (m + 1 + 1) / 2)).testBit n = true) : Rep n (m + 1) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, y, hy, hxy⟩ := B_sound _ h.2
  exact ⟨Nat.succ_pos m, x, y, hy, by omega⟩

private theorem st_inv (k : ℕ) :
    (∀ n, (st k).1.testBit n = true → ∃ z, z ≤ k ∧ Rep n z) ∧
    (∀ n, (st k).2.testBit n = true → ∃ z1 z2, z1 ≠ z2 ∧ Rep n z1 ∧ Rep n z2) := by
  induction k with
  | zero =>
    have h0 : st 0 = (0, 0) := rfl
    simp [h0]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun n h => ?_, fun n h => ?_⟩
    · simp only [st_succ, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨z, hz, hr⟩ := ih1 n h
        exact ⟨z, by omega, hr⟩
      · exact ⟨m + 1, le_rfl, shift_sound m n h⟩
    · simp only [st_succ, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · exact ih2 n h
      · obtain ⟨z, hz, hr⟩ := ih1 n h1
        exact ⟨z, m + 1, by omega, hr, shift_sound m n h2⟩

private theorem mask_bit {l : List ℕ} {n : ℕ} (hn : n ∉ l) (h2 : n < 100001) :
    ((2 ^ 100001 - 1) ^^^ orSh 1 l).testBit n = true := by
  have hf : (orSh 1 l).testBit n = false := by
    cases hc : (orSh 1 l).testBit n
    · rfl
    · exact absurd (testBit_orSh_one hc) hn
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hf]
  simp [h2]

/-- The single kernel computation. -/
private theorem check1 : (st 446).1 &&& MASK1 = MASK1 := by decide +kernel

private theorem check2 : (st 446).2 &&& MASK2 = MASK2 := by decide +kernel

private theorem bit_of_mask {M K n : ℕ} (hM : M &&& K = K) (hK : K.testBit n = true) :
    M.testBit n = true := by
  have h := congrArg (fun t => Nat.testBit t n) hM
  simp only [Nat.testBit_and, hK, Bool.and_true] at h
  exact h

/-! ### Counting -/

private theorem rep_finite (n : ℕ) : Set.Finite {x : ℕ × ℕ × ℕ | 0 < x.2.1 ∧ 0 < x.2.2 ∧
    x.1 ^ 4 + Nat.totient (x.2.1 ^ 2) + x.2.2 * (x.2.2 + 1) / 2 = n} := by
  apply (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) :
    Finset (ℕ × ℕ × ℕ)).finite_toSet.subset
  rintro ⟨x, y, z⟩ ⟨hy, hz, h⟩
  dsimp only at hy hz h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  have hx : x ≤ x ^ 4 := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ 4 := Nat.pow_le_pow_right hx (by norm_num)
  have hyt : y ≤ Nat.totient (y ^ 2) := by
    rw [totient_sq y hy]
    exact Nat.le_mul_of_pos_right y (Nat.totient_pos.mpr hy)
  have hzt : z ≤ z * (z + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  refine ⟨by omega, by omega, by omega⟩

private theorem mem_of_rep {n z : ℕ} (h : Rep n z) : ∃ x y, (x, y, z) ∈ {x : ℕ × ℕ × ℕ |
    0 < x.2.1 ∧ 0 < x.2.2 ∧ x.1 ^ 4 + Nat.totient (x.2.1 ^ 2) + x.2.2 * (x.2.2 + 1) / 2 = n} := by
  obtain ⟨hz, x, y, hy, he⟩ := h
  exact ⟨x, y, hy, hz, he⟩

private theorem a_pos {n z : ℕ} (h : Rep n z) : 0 < a n := by
  obtain ⟨x, y, hm⟩ := mem_of_rep h
  exact (Set.ncard_pos (rep_finite n)).mpr ⟨_, hm⟩

private theorem a_ne_one {n z1 z2 : ℕ} (hne : z1 ≠ z2) (h1 : Rep n z1) (h2 : Rep n z2) :
    a n ≠ 1 := by
  obtain ⟨x1, y1, hm1⟩ := mem_of_rep h1
  obtain ⟨x2, y2, hm2⟩ := mem_of_rep h2
  have hlt : 1 < a n := (Set.one_lt_ncard (rep_finite n)).mpr
    ⟨_, hm1, _, hm2, fun he => hne (congrArg (fun t => t.2.2) he)⟩
  omega

private theorem a_ne_one_of {n x1 y1 z1 x2 y2 z2 : ℕ} (hne : (x1, y1, z1) ≠ (x2, y2, z2))
    (hy1 : 0 < y1) (hz1 : 0 < z1) (he1 : x1 ^ 4 + Nat.totient (y1 ^ 2) + z1 * (z1 + 1) / 2 = n)
    (hy2 : 0 < y2) (hz2 : 0 < z2) (he2 : x2 ^ 4 + Nat.totient (y2 ^ 2) + z2 * (z2 + 1) / 2 = n) :
    a n ≠ 1 := by
  have hlt : 1 < a n := (Set.one_lt_ncard (rep_finite n)).mpr
    ⟨(x1, y1, z1), ⟨hy1, hz1, he1⟩, (x2, y2, z2), ⟨hy2, hz2, he2⟩, hne⟩
  omega

private theorem phi_sq_val (y v : ℕ) (hy : 0 < y) (h : y * cop y y = v) :
    Nat.totient (y ^ 2) = v := by
  rw [totient_sq y hy, totient_eq_cop, h]

end A262982Fin

open A262982Fin OMA.S_oeis_a262982 in
theorem OMA.solution : OMA.R_oeis_a262982_R1.H1 := by
  intro n hn1 hn2
  have hlt : n < 100001 := by omega
  have hpos : 0 < a n := by
    have hb := bit_of_mask check1 (mask_bit (l := [0, 1]) (by simp; omega) hlt)
    obtain ⟨z, -, hr⟩ := (st_inv 446).1 n hb
    exact a_pos hr
  refine ⟨hpos, fun ha => ?_⟩
  by_contra hL
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hL
  have p1 : Nat.totient (1 ^ 2) = 1 := phi_sq_val 1 1 (by norm_num) (by decide +kernel)
  have p2 : Nat.totient (2 ^ 2) = 2 := phi_sq_val 2 2 (by norm_num) (by decide +kernel)
  have p12 : Nat.totient (12 ^ 2) = 48 := phi_sq_val 12 48 (by norm_num) (by decide +kernel)
  have p16 : Nat.totient (16 ^ 2) = 128 := phi_sq_val 16 128 (by norm_num) (by decide +kernel)
  by_cases h3 : n = 3
  · subst h3
    exact a_ne_one_of (x1 := 0) (y1 := 2) (z1 := 1) (x2 := 1) (y2 := 1) (z2 := 1) (by decide)
      (by norm_num) (by norm_num) (by rw [p2]; norm_num) (by norm_num) (by norm_num) (by rw [p1]; norm_num) ha
  by_cases h5 : n = 5
  · subst h5
    exact a_ne_one_of (x1 := 0) (y1 := 2) (z1 := 2) (x2 := 1) (y2 := 1) (z2 := 2) (by decide)
      (by norm_num) (by norm_num) (by rw [p2]; norm_num) (by norm_num) (by norm_num) (by rw [p1]; norm_num) ha
  by_cases h480 : n = 480
  · subst h480
    exact a_ne_one_of (x1 := 1) (y1 := 16) (z1 := 26) (x2 := 3) (y2 := 12) (z2 := 26) (by decide)
      (by norm_num) (by norm_num) (by rw [p16]; norm_num) (by norm_num) (by norm_num) (by rw [p12]; norm_num) ha
  have hEX : n ∉ EX := by
    simp only [EX, List.mem_cons, List.mem_nil_iff, or_false]
    omega
  have hb := bit_of_mask check2 (mask_bit hEX hlt)
  obtain ⟨z1, z2, hne, hr1, hr2⟩ := (st_inv 446).2 n hb
  exact a_ne_one hne hr1 hr2 ha
