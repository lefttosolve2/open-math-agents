import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1

-- Step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H2:
--   hypothesis H2 of reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1
-- H2 := ∀ m ∈ {179, 183, 189, 191, 193, 209, 213, 219}, ∃ M, IsButsonHadamard (n := 2*m) 4 M
--
-- Witnesses (all verified row pair by row pair via ButsonSignedBlockCompression.of_blocks):
-- * m = 179 (n = 358): Kishan Vats (github.com/vatskishan03/Hadamard, C358.json),
--     character-bordered Szöllősi construction on Z_2^4 × Z_11 with 6×6 border.
-- * m = 183, 191, 209, 213 (n = 366, 382, 418, 426): Kishan Vats (C366, C382, C418 via CRT, C426),
--     cyclic Szöllősi arrays (Szöllősi, arXiv:2603.09572, Thm 4).
-- * m = 189 (n = 378): 18×18 block-circulant of length 21 from Vlad Zaitsev's Z_3 × Z_3 template
--     (QH738, cs.uleth.ca/~zaitsevv/quaternary.html) combined with the Yamada/Turyn pair of order 21.
-- * m = 193 (n = 386): Miyamoto / Seberry-Yamada Lemma 26 construction for q = 193 with
--     symmetric real Hadamard H_96 = H_12 ⊗ H_8.
-- * m = 219 (n = 438): Vlad Zaitsev's QH438 (cs.uleth.ca/~zaitsevv/quaternary.html),
--     2-row bordered 4×4 circulant/back-circulant array of size 109.
--
-- Checker framework: adapted from Jay Trotter's H3 and DrGrok's H1 base-512 bitmask checker.

/-!
# Full-matrix `BH(n, 4)` certificates for `n ∈ {358, 366, 378, 382, 386, 418, 426, 438}`

Each matrix is represented as two `±1` blocks `(A, B)` (`phase (A i j) (B i j)`) stored as `Nat`
row bitmasks (`bit j` set iff entry is `-1`). Every order has `n < 511`, so base-`512` digit
spreading checks all off-diagonal real and imaginary Gram conditions in the kernel.
-/

namespace ButsonH2Checker

open ButsonHadamardMatrix

/-- Spread the low `n` bits of `x` into base-`512` digits. -/
def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + 512 * spread n (x / 2)

/-- Number of set bits among the low `n` bits. -/
def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + cnt n (x / 2)

theorem land_split {a b s t : ℕ} (ha : a < 2 ^ 9) (hb : b < 2 ^ 9) :
    (a + 2 ^ 9 * s) &&& (b + 2 ^ 9 * t) = (a &&& b) + 2 ^ 9 * (s &&& t) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hab : a &&& b < 2 ^ 9 := Nat.and_lt_two_pow a hb
  rw [add_comm a, add_comm b, add_comm (a &&& b), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hab]
  split_ifs <;> simp [Nat.testBit_and]

theorem mod_two_and (x y : ℕ) : x % 2 &&& y % 2 = (x &&& y) % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (2:ℕ) = 2 ^ 1 from rfl]
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  cases decide (i < 1) <;> simp

theorem div_two_and (x y : ℕ) : (x &&& y) / 2 = x / 2 &&& y / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_div_two]

theorem spread_land (n : ℕ) : ∀ x y, spread n x &&& spread n y = spread n (x &&& y) := by
  induction n with
  | zero => intro x y; simp [spread]
  | succ n ih =>
    intro x y
    simp only [spread]
    rw [show (512:ℕ) = 2 ^ 9 from rfl,
      land_split (lt_of_lt_of_le (Nat.mod_lt x two_pos) (by norm_num))
        (lt_of_lt_of_le (Nat.mod_lt y two_pos) (by norm_num)),
      ih, mod_two_and, div_two_and]

theorem spread_modEq (n : ℕ) : ∀ x, spread n x ≡ cnt n x [MOD 511] := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [spread, cnt]
    have h1 : 512 * spread n (x / 2) ≡ 1 * cnt n (x / 2) [MOD 511] :=
      Nat.ModEq.mul (by decide) (ih _)
    rw [one_mul] at h1
    exact Nat.ModEq.add_left _ h1

theorem cnt_le (n : ℕ) : ∀ x, cnt n x ≤ n := by
  induction n with
  | zero => intro x; simp [cnt]
  | succ n ih =>
    intro x
    simp only [cnt]
    have := Nat.mod_lt x two_pos
    have := ih (x / 2)
    omega

theorem spread_mod {n : ℕ} (hn : n < 511) (x : ℕ) : spread n x % 511 = cnt n x := by
  rw [spread_modEq n x]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (cnt_le n x) hn)

theorem sum_ind (n : ℕ) : ∀ x : ℕ,
    (∑ j : Fin n, (if x.testBit j then (1:ℤ) else 0)) = (cnt n x : ℤ) := by
  induction n with
  | zero => intro x; simp [cnt]
  | succ n ih =>
    intro x
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, ← Nat.testBit_div_two, ih, cnt, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem sign_mul (p q : Bool) :
    (if p then (-1:ℤ) else 1) * (if q then -1 else 1) =
      1 - 2 * (if p then 1 else 0) - 2 * (if q then 1 else 0) + 4 * (if (p && q) then 1 else 0) := by
  cases p <;> cases q <;> decide

theorem dot (n x y : ℕ) :
    (∑ j : Fin n, (if x.testBit j then (-1:ℤ) else 1) * (if y.testBit j then -1 else 1)) =
      n - 2 * (cnt n x : ℤ) - 2 * (cnt n y : ℤ) + 4 * (cnt n (x &&& y) : ℤ) := by
  simp only [sign_mul, ← Nat.testBit_and]
  rw [← sum_ind, ← sum_ind, ← sum_ind]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  simp

/-- Spread a row pair. -/
def sp (n : ℕ) (r : ℕ × ℕ) : ℕ × ℕ := (spread n r.1, spread n r.2)

/-- Mask for one level of the fast spread: low `b` bits of every block of `18 * b` bits. -/
def msk (b : ℕ) : ℕ := (2 ^ b - 1) * ((2 ^ (18 * b * (256 / b)) - 1) / (2 ^ (18 * b) - 1))

/-- One level of the fast spread: move the high half of every block up by `8 * b` bits. -/
def lvl (b x : ℕ) : ℕ := (x &&& msk b) ||| ((x &&& (msk b <<< b)) <<< (8 * b))

/-- Fast spread into base-`512` digits (agrees with `spread n` below `2 ^ n`; checked per row in the kernel). -/
def fspread (x : ℕ) : ℕ :=
  lvl 1 (lvl 2 (lvl 4 (lvl 8 (lvl 16 (lvl 32 (lvl 64 (lvl 128 (lvl 256 x))))))))

/-- Fast spread of a row pair. -/
def fsp (r : ℕ × ℕ) : ℕ × ℕ := (fspread r.1, fspread r.2)

/-- Rotation of the low `m` bits of `P` by `(u * i) % m` (row generator for circulant blocks). -/
def hr (m P u i : ℕ) : ℕ :=
  ((P % 2 ^ m) >>> ((u * i) % m)) ||| ((P % 2 ^ ((u * i) % m)) <<< (m - (u * i) % m))

/-- Parallel cyclic left rotation of `w`-bit blocks by `i` (`rep` has bit `0` set in each block). -/
def hrm (w rep x i : ℕ) : ℕ :=
  ((x &&& ((2 ^ (w - i) - 1) * rep)) <<< i) |||
  ((x &&& (((2 ^ i - 1) * rep) <<< (w - i))) >>> (w - i))

/-- Parallel cyclic right rotation of `w`-bit blocks by `i`. -/
def hrmR (w rep x i : ℕ) : ℕ :=
  hrm w rep x ((w - i % w) % w)

/-- Gram conditions for one pair of spread rows (real and imaginary parts). -/
def good (n : ℕ) (p q : ℕ × ℕ) : Bool :=
  (n + 2 * ((p.1 &&& q.1) % 511 + (p.2 &&& q.2) % 511) ==
      p.1 % 511 + q.1 % 511 + p.2 % 511 + q.2 % 511) &&
  (p.1 % 511 + q.2 % 511 + 2 * ((p.2 &&& q.1) % 511) ==
      p.2 % 511 + q.1 % 511 + 2 * ((p.1 &&& q.2) % 511))

theorem good_symm (n : ℕ) (p q : ℕ × ℕ) (h : good n p q = true) : good n q p = true := by
  simp only [good, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rw [Nat.land_comm q.1 p.1, Nat.land_comm q.2 p.2, Nat.land_comm q.2 p.1, Nat.land_comm q.1 p.2]
  omega

/-- `heads r l c`: for the first `c` elements `x` of `l`, `r x y` for all later `y`. -/
def heads {α : Type} (r : α → α → Bool) : List α → ℕ → Bool
  | [], _ => true
  | _, 0 => true
  | x :: xs, c + 1 => xs.all (r x) && heads r xs c

theorem heads_spec {α : Type} (r : α → α → Bool) (l : List α) : ∀ c s, heads r (l.drop s) c = true →
    ∀ i k (hi : i < l.length) (hk : k < l.length), s ≤ i → i < s + c → i < k → r l[i] l[k] = true := by
  intro c
  induction c with
  | zero => intro s _ i k hi hk h1 h2; omega
  | succ c ih =>
    intro s h i k hi hk h1 h2 h3
    have hs : s < l.length := by omega
    rw [List.drop_eq_getElem_cons hs] at h
    simp only [heads, Bool.and_eq_true, List.all_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · apply h.1
      have hlen : k - (s + 1) < (l.drop (s + 1)).length := by simp; omega
      have hm := List.getElem_mem hlen
      simp only [List.getElem_drop] at hm
      have e : s + 1 + (k - (s + 1)) = k := by omega
      simpa [e] using hm
    · exact ih (s + 1) h.2 i k hi hk (by omega) (by omega) h3

/-- Generic full-matrix certificate: rows are `(A-mask, B-mask)` with bit `j` set iff the entry is
`-1`; `S = rows.map (sp n)` given as a literal; all pairs `i < k` satisfy `good`. -/
theorem of_rows (n : ℕ) (hn : n < 511) (rows S : List (ℕ × ℕ)) (hlen : rows.length = n)
    (hS : rows.map (sp n) = S)
    (hpairs : ∀ i k (hi : i < S.length) (hk : k < S.length), i < k → good n S[i] S[k] = true) :
    ∃ M, IsButsonHadamard (n := n) 4 M := by
  have hSl : S.length = n := by rw [← hS, List.length_map, hlen]
  let ra : Fin n → ℕ := fun i => (rows.getD i (0, 0)).1
  let rb : Fin n → ℕ := fun i => (rows.getD i (0, 0)).2
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => if (ra i).testBit j then -1 else 1
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => if (rb i).testBit j then -1 else 1
  have hgood : ∀ i k : Fin n, i ≠ k → good n (sp n (rows.getD i (0, 0))) (sp n (rows.getD k (0, 0))) = true := by
    intro i k h
    have hi : (i : ℕ) < rows.length := by rw [hlen]; exact i.2
    have hk : (k : ℕ) < rows.length := by rw [hlen]; exact k.2
    have hiS : (i : ℕ) < S.length := by rw [hSl]; exact i.2
    have hkS : (k : ℕ) < S.length := by rw [hSl]; exact k.2
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
    have ei : sp n rows[(i : ℕ)] = S[(i : ℕ)] := by simp [← hS]
    have ek : sp n rows[(k : ℕ)] = S[(k : ℕ)] := by simp [← hS]
    rw [ei, ek]
    have hne : (i : ℕ) ≠ k := fun e => h (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hpairs i k hiS hkS hlt
    · exact good_symm n _ _ (hpairs k i hkS hiS hgt)
  have facts : ∀ i k : Fin n, i ≠ k →
      n + 2 * (cnt n (ra i &&& ra k) + cnt n (rb i &&& rb k)) =
          cnt n (ra i) + cnt n (ra k) + cnt n (rb i) + cnt n (rb k) ∧
        cnt n (ra i) + cnt n (rb k) + 2 * cnt n (rb i &&& ra k) =
          cnt n (rb i) + cnt n (ra k) + 2 * cnt n (ra i &&& rb k) := by
    intro i k h
    have g := hgood i k h
    simp only [good, sp, spread_land, spread_mod hn, Bool.and_eq_true, beq_iff_eq] at g
    exact g
  refine ButsonSignedBlockCompression.of_blocks A B ?_ ?_ ?_
  · intro i j
    simp only [A, B]
    constructor <;> split_ifs <;> simp
  · intro i k
    by_cases h : i = k
    · subst h
      simp only [if_true]
      have : ∀ j, A i j * A i j + B i j * B i j = 2 := by
        intro j; simp only [A, B]; split_ifs <;> norm_num
      simp [this, mul_comm]
    · simp only [h, if_false, Finset.sum_add_distrib, A, B, dot]
      have f := (facts i k h).1
      have f' : (n : ℤ) + 2 * ((cnt n (ra i &&& ra k) : ℤ) + cnt n (rb i &&& rb k)) =
          cnt n (ra i) + cnt n (ra k) + cnt n (rb i) + cnt n (rb k) := by exact_mod_cast f
      linarith
  · intro i k
    by_cases h : i = k
    · subst h
      simp [mul_comm]
    · simp only [Finset.sum_sub_distrib, A, B, dot]
      have f := (facts i k h).2
      have f' : (cnt n (ra i) : ℤ) + cnt n (rb k) + 2 * (cnt n (rb i &&& ra k) : ℤ) =
          cnt n (rb i) + cnt n (ra k) + 2 * cnt n (ra i &&& rb k) := by exact_mod_cast f
      linarith

end ButsonH2Checker

namespace TBorder358
open ButsonHadamardMatrix ButsonH2Checker

def rep176 : ℕ := 0x200400801002004008010020040080100200400801

def cosetTop (bdA lA rA bdB lB rB : ℕ) : List (ℕ × ℕ) :=
  (List.range 11).map (fun i =>
    ((bdA ||| (hrm 11 rep176 lA i <<< 6)) ||| (hrmR 11 rep176 rA i <<< 182),
     (bdB ||| (hrm 11 rep176 lB i <<< 6)) ||| (hrm 11 rep176 rB i <<< 182)))

def cosetBot (bdA lA rA bdB lB rB : ℕ) : List (ℕ × ℕ) :=
  (List.range 11).map (fun i =>
    ((bdA ||| (hrm 11 rep176 lA i <<< 6)) ||| (hrm 11 rep176 rA i <<< 182),
     (bdB ||| (hrmR 11 rep176 lB i <<< 6)) ||| (hrm 11 rep176 rB i <<< 182)))

def border : List (ℕ × ℕ) := [
  (0x7ffffe000007ffffe000007ffffe000007ffffe003fffff000003fffff000003fffff000003fffff0000007, 0x3fffff000003fffff000003fffff000003fffff000003fffff000003fffff000003fffff000003fffff0000014),
  (0x3ff800001fffff800001fffff800001fffff800001ffffffff000003fffff000003fffff000003fffff0000037, 0xfffffc00000fffffc00000fffffc00000fffffffffff000003fffff000003fffff000003fffff0000033),
  (0x3fffff000003fffff000003fffff000003fffff000000007ffffe000007ffffe000007ffffe000007ffffe0034, 0x7ffffe000007ffffe000007ffffe000007ffffe003ff800ffe003ff800ffe003ff800ffe003ff800ffe0006),
  (0xfffffc00000fffffc00000fffffc00000fffffc007ffffe000007ffffe000007ffffe000007ffffe001f, 0x3ff800001fffff800001fffff800001fffff800001fffff800ffe003ff800ffe003ff800ffe003ff800ffe002e),
  (0x3ff800ffe003ff800ffe003ff800ffe003ff800ffe003ff800ffe003ff800ffe003ff800ffe003ff800ffe001a, 0x3ff800ffe003ff800ffe003ff800ffe003ff800ffe000007ffffe000007ffffe000007ffffe000007ffffe0012),
  (0x7ff001ffc007ff001ffc007ff001ffc007ff001fffff800ffe003ff800ffe003ff800ffe003ff800ffe003e, 0x7ff001ffc007ff001ffc007ff001ffc007ff001ffc007ffffe000007ffffe000007ffffe000007ffffe001d)
]

def rows0 : List (ℕ × ℕ) :=
  border ++
  cosetTop 0x0 0x73bbd884493210e777b493dec421cec934ca99532d6b 0xf53c6a620f4989ea78d0f4e35313d48f401602c05e2e 0x0 0x33181cb430d2d066303b0dc0e5a0cc30dccf99f33a94 0x6a58b3849ace00d4b149a2c59c01ac9a55eabd57e36 ++
  cosetTop 0x3c 0xdece764990873a42249ef6211bda49b9d4ca996b5a65 0xe35ea47a4c4f533107a71a989c687a7a901602f1700b 0x3c 0xc0e661869683305a186e072d181d86998ccf99d4a667 0x2c40d64d67006b9c24d162ce058a4d03555eabf1b2af ++
  cosetTop 0x1b 0x21124dceef6ded24c8439d73b24f7b1084cb5ad32a65 0x9883d3d4f1ae343d2627a9f523d38d4c40178b80580b 0x33 0x2d0c34cc607c0ec34b4198330c3703968ccea5333e67 0xce12681a9622c526b3803506b268b167055f8d957aaf ++
  cosetTop 0x27 0x9264237b39d927bd9ce908926e74846f6ad699532a65 0x1e93138d7a91e9c6bd4cc41e9ea66271ac5c02c0580b 0xf 0x61a5a30399861b81ccc16861a660b460752999f33e67 0x9359c0b10359345881ae709340d738162c6cabd57aaf ++
  cosetTop 0x0 0x210e777b49373bbd8844934ca99532d6bdec421cec93 0x989ea78d0f4f53c6a620f401602c05e2ee35313d48f4 0x0 0x2d066303b0d33181cb430dccf99f33a94c0e5a0cc30d 0xce00d4b149a06a58b3849a55eabd57e362c59c01ac9a ++
  cosetTop 0x3c 0x73a42249ef6dece76499084ca996b5a65211bda49b9d 0xf533107a71ae35ea47a4c401602f1700b989c687a7a9 0x3c 0x3305a186e07c0e66186968ccf99d4a6672d181d86998 0x6b9c24d1622c40d64d67055eabf1b2afce058a4d035 ++
  cosetTop 0x1b 0xded24c8439d21124dceef64cb5ad32a6573b24f7b108 0xe343d2627a99883d3d4f1a0178b80580bf523d38d4c4 0x33 0xc0ec34b41982d0c34cc607ccea5333e67330c3703968 0x2c526b38035ce12681a96255f8d957aaf06b268b1670 ++
  cosetTop 0x27 0x927bd9ce9089264237b39dad699532a65926e74846f6 0x1e9c6bd4cc41e93138d7a9c5c02c0580b1e9ea66271a 0xf 0x61b81ccc16861a5a30399852999f33e6761a660b4607 0x9345881ae709359c0b1035c6cabd57aaf9340d738162

def rows1 : List (ℕ × ℕ) :=
  cosetTop 0x0 0xdec421cec934ca99532d6b73bbd884493210e777b493 0xe35313d48f401602c05e2ef53c6a620f4989ea78d0f4 0x0 0xc0e5a0cc30dccf99f33a9433181cb430d2d066303b0d 0x2c59c01ac9a55eabd57e3606a58b3849ace00d4b149a ++
  cosetTop 0x3c 0x211bda49b9d4ca996b5a65dece764990873a42249ef6 0x989c687a7a901602f1700be35ea47a4c4f533107a71a 0x3c 0x2d181d86998ccf99d4a667c0e661869683305a186e07 0xce058a4d03555eabf1b2af2c40d64d67006b9c24d162 ++
  cosetTop 0x1b 0x73b24f7b1084cb5ad32a6521124dceef6ded24c8439d 0xf523d38d4c40178b80580b9883d3d4f1ae343d2627a9 0x33 0x330c3703968ccea5333e672d0c34cc607c0ec34b4198 0x6b268b167055f8d957aafce12681a9622c526b38035 ++
  cosetTop 0x27 0x926e74846f6ad699532a659264237b39d927bd9ce908 0x1e9ea66271ac5c02c0580b1e93138d7a91e9c6bd4cc4 0xf 0x61a660b460752999f33e6761a5a30399861b81ccc168 0x9340d738162c6cabd57aaf9359c0b10359345881ae70 ++
  cosetTop 0x0 0x4ca99532d6bdec421cec93210e777b49373bbd884493 0x1602c05e2ee35313d48f4989ea78d0f4f53c6a620f4 0x0 0xccf99f33a94c0e5a0cc30d2d066303b0d33181cb430d 0x55eabd57e362c59c01ac9ace00d4b149a06a58b3849a ++
  cosetTop 0x3c 0x4ca996b5a65211bda49b9d73a42249ef6dece7649908 0x1602f1700b989c687a7a9f533107a71ae35ea47a4c4 0x3c 0xccf99d4a6672d181d869983305a186e07c0e66186968 0x55eabf1b2afce058a4d03506b9c24d1622c40d64d670 ++
  cosetTop 0x1b 0x4cb5ad32a6573b24f7b108ded24c8439d21124dceef6 0x178b80580bf523d38d4c4e343d2627a99883d3d4f1a 0x33 0xccea5333e67330c3703968c0ec34b41982d0c34cc607 0x55f8d957aaf06b268b16702c526b38035ce12681a962 ++
  cosetTop 0x27 0xad699532a65926e74846f6927bd9ce9089264237b39d 0xc5c02c0580b1e9ea66271a1e9c6bd4cc41e93138d7a9 0xf 0x52999f33e6761a660b460761b81ccc16861a5a303998 0xc6cabd57aaf9340d7381629345881ae709359c0b1035

def rows2 : List (ℕ × ℕ) :=
  cosetBot 0x16 0x5831a0735921ccb06345928d039960d92eabd57aaec6 0xcce7e34bcf2d2f99cfc4f23f1a5f33cf2330660cc56b 0x16 0xf53c6a620f4989ea78d0f4e35313d48f401602c05e2e 0x8c44277bb6cdef18884b6c213bde3136cb3566acd294 ++
  cosetBot 0x25 0x8d0b06c90e658239ac94681cd1a2c92c1eabd5763755 0x3f199e79697ccfa5e791f8d2e7e279667330662b5998 0x31 0xe35ea47a4c4f533107a71a989c687a7a901602f1700b 0x213189b66f78c5bddb6109dee425b6462b356694a59a ++
  cosetBot 0x2a 0x1cd64960c688d1648732c158364a340e6eabb1baaf55 0xd2f3cb339f83f13cb4be67ccf3c8fc6973315accc198 0x2a 0x9883d3d4f1ae343d2627a9f523d38d4c40178b80580b 0xdeedb231109212db37bc628c4db084ef7b34a52cd59a ++
  cosetBot 0x19 0xb2439a342c1b251a1608e6b24b0473468d8dd57aaf55 0x9e5a5cfc6679e47e333e979e599f4b9f8ad6660cc198 0xd 0x1e93138d7a91e9c6bd4cc41e9ea66271ac5c02c0580b 0x6d9bdc84c626d8426316f76d918b7b90952966acd59a ++
  cosetBot 0x16 0x1ccb06345925831a073592eabd57aaec68d039960d92 0xd2f99cfc4f2cce7e34bcf2330660cc56b3f1a5f33cf2 0x16 0x989ea78d0f4f53c6a620f401602c05e2ee35313d48f4 0xdef18884b6c8c44277bb6cb3566acd294213bde3136c ++
  cosetBot 0x25 0x58239ac94688d0b06c90e6eabd57637551cd1a2c92c1 0xccfa5e791f83f199e79697330662b5998d2e7e279667 0x31 0xf533107a71ae35ea47a4c401602f1700b989c687a7a9 0x8c5bddb6109213189b66f7b356694a59adee425b6462 ++
  cosetBot 0x2a 0x8d1648732c11cd64960c68eabb1baaf5558364a340e6 0x3f13cb4be67d2f3cb339f83315accc198ccf3c8fc697 0x2a 0xe343d2627a99883d3d4f1a0178b80580bf523d38d4c4 0x212db37bc62deedb231109b34a52cd59a8c4db084ef7 ++
  cosetBot 0x19 0xb251a1608e6b2439a342c1d8dd57aaf55b24b0473468 0x9e47e333e979e5a5cfc667ad6660cc1989e599f4b9f8 0xd 0x1e9c6bd4cc41e93138d7a9c5c02c0580b1e9ea66271a 0x6d8426316f76d9bdc84c6252966acd59a6d918b7b909

def rows3 : List (ℕ × ℕ) :=
  cosetBot 0x16 0x8d039960d92eabd57aaec65831a0735921ccb0634592 0x3f1a5f33cf2330660cc56bcce7e34bcf2d2f99cfc4f2 0x16 0xe35313d48f401602c05e2ef53c6a620f4989ea78d0f4 0x213bde3136cb3566acd2948c44277bb6cdef18884b6c ++
  cosetBot 0x25 0x1cd1a2c92c1eabd57637558d0b06c90e658239ac9468 0xd2e7e279667330662b59983f199e79697ccfa5e791f8 0x31 0x989c687a7a901602f1700be35ea47a4c4f533107a71a 0xdee425b6462b356694a59a213189b66f78c5bddb6109 ++
  cosetBot 0x2a 0x58364a340e6eabb1baaf551cd64960c688d1648732c1 0xccf3c8fc6973315accc198d2f3cb339f83f13cb4be67 0x2a 0xf523d38d4c40178b80580b9883d3d4f1ae343d2627a9 0x8c4db084ef7b34a52cd59adeedb231109212db37bc62 ++
  cosetBot 0x19 0xb24b0473468d8dd57aaf55b2439a342c1b251a1608e6 0x9e599f4b9f8ad6660cc1989e5a5cfc6679e47e333e97 0xd 0x1e9ea66271ac5c02c0580b1e93138d7a91e9c6bd4cc4 0x6d918b7b90952966acd59a6d9bdc84c626d8426316f7 ++
  cosetBot 0x16 0xeabd57aaec68d039960d921ccb06345925831a073592 0x330660cc56b3f1a5f33cf2d2f99cfc4f2cce7e34bcf2 0x16 0x1602c05e2ee35313d48f4989ea78d0f4f53c6a620f4 0xb3566acd294213bde3136cdef18884b6c8c44277bb6c ++
  cosetBot 0x25 0xeabd57637551cd1a2c92c158239ac94688d0b06c90e6 0x330662b5998d2e7e279667ccfa5e791f83f199e79697 0x31 0x1602f1700b989c687a7a9f533107a71ae35ea47a4c4 0xb356694a59adee425b64628c5bddb6109213189b66f7 ++
  cosetBot 0x2a 0xeabb1baaf5558364a340e68d1648732c11cd64960c68 0x3315accc198ccf3c8fc6973f13cb4be67d2f3cb339f8 0x2a 0x178b80580bf523d38d4c4e343d2627a99883d3d4f1a 0xb34a52cd59a8c4db084ef7212db37bc62deedb231109 ++
  cosetBot 0x19 0xd8dd57aaf55b24b0473468b251a1608e6b2439a342c1 0xad6660cc1989e599f4b9f89e47e333e979e5a5cfc667 0xd 0xc5c02c0580b1e9ea66271a1e9c6bd4cc41e93138d7a9 0x52966acd59a6d918b7b9096d8426316f76d9bdc84c62

def rows : List (ℕ × ℕ) := (rows0 ++ rows1) ++ (rows2 ++ rows3)
def S0 : List (ℕ × ℕ) := rows0.map fsp
def S1 : List (ℕ × ℕ) := rows1.map fsp
def S2 : List (ℕ × ℕ) := rows2.map fsp
def S3 : List (ℕ × ℕ) := rows3.map fsp
def S : List (ℕ × ℕ) := (S0 ++ S1) ++ (S2 ++ S3)

theorem rows_len : rows.length = 358 := by decide +kernel

theorem S0_eq : rows0.map (sp 358) = S0 := by decide +kernel

theorem S1_eq : rows1.map (sp 358) = S1 := by decide +kernel

theorem S2_eq : rows2.map (sp 358) = S2 := by decide +kernel

theorem S3_eq : rows3.map (sp 358) = S3 := by decide +kernel

theorem S_eq : rows.map (sp 358) = S := by
  simp only [rows, S, List.map_append, S0_eq, S1_eq, S2_eq, S3_eq]

theorem S_len : S.length = 358 := by rw [← S_eq, List.length_map, rows_len]

def R (p q : ℕ × ℕ) : Bool := good 358 p q

theorem chunk0 : heads R (S.drop 0) 12 = true := by decide +kernel

theorem chunk1 : heads R (S.drop 12) 13 = true := by decide +kernel

theorem chunk2 : heads R (S.drop 25) 13 = true := by decide +kernel

theorem chunk3 : heads R (S.drop 38) 14 = true := by decide +kernel

theorem chunk4 : heads R (S.drop 52) 15 = true := by decide +kernel

theorem chunk5 : heads R (S.drop 67) 15 = true := by decide +kernel

theorem chunk6 : heads R (S.drop 82) 16 = true := by decide +kernel

theorem chunk7 : heads R (S.drop 98) 17 = true := by decide +kernel

theorem chunk8 : heads R (S.drop 115) 19 = true := by decide +kernel

theorem chunk9 : heads R (S.drop 134) 21 = true := by decide +kernel

theorem chunk10 : heads R (S.drop 155) 23 = true := by decide +kernel

theorem chunk11 : heads R (S.drop 178) 27 = true := by decide +kernel

theorem chunk12 : heads R (S.drop 205) 33 = true := by decide +kernel

theorem chunk13 : heads R (S.drop 238) 46 = true := by decide +kernel

theorem chunk14 : heads R (S.drop 284) 74 = true := by decide +kernel

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 358 S[i] S[k] = true := by
  have hi' : i < 358 := S_len ▸ hi
  by_cases h0 : i < 12
  · exact heads_spec R S 12 0 chunk0 i k hi hk (by omega) (by omega) hik
  by_cases h1 : i < 25
  · exact heads_spec R S 13 12 chunk1 i k hi hk (by omega) (by omega) hik
  by_cases h2 : i < 38
  · exact heads_spec R S 13 25 chunk2 i k hi hk (by omega) (by omega) hik
  by_cases h3 : i < 52
  · exact heads_spec R S 14 38 chunk3 i k hi hk (by omega) (by omega) hik
  by_cases h4 : i < 67
  · exact heads_spec R S 15 52 chunk4 i k hi hk (by omega) (by omega) hik
  by_cases h5 : i < 82
  · exact heads_spec R S 15 67 chunk5 i k hi hk (by omega) (by omega) hik
  by_cases h6 : i < 98
  · exact heads_spec R S 16 82 chunk6 i k hi hk (by omega) (by omega) hik
  by_cases h7 : i < 115
  · exact heads_spec R S 17 98 chunk7 i k hi hk (by omega) (by omega) hik
  by_cases h8 : i < 134
  · exact heads_spec R S 19 115 chunk8 i k hi hk (by omega) (by omega) hik
  by_cases h9 : i < 155
  · exact heads_spec R S 21 134 chunk9 i k hi hk (by omega) (by omega) hik
  by_cases h10 : i < 178
  · exact heads_spec R S 23 155 chunk10 i k hi hk (by omega) (by omega) hik
  by_cases h11 : i < 205
  · exact heads_spec R S 27 178 chunk11 i k hi hk (by omega) (by omega) hik
  by_cases h12 : i < 238
  · exact heads_spec R S 33 205 chunk12 i k hi hk (by omega) (by omega) hik
  by_cases h13 : i < 284
  · exact heads_spec R S 46 238 chunk13 i k hi hk (by omega) (by omega) hik
  exact heads_spec R S 74 284 chunk14 i k hi hk (by omega) (by omega) hik

/-- `BH(358, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 358) 4 M :=
  of_rows 358 (by norm_num) rows S rows_len S_eq pairs

end TBorder358


namespace Cyc366
open ButsonHadamardMatrix ButsonH2Checker

def topRow (i : ℕ) : ℕ × ℕ :=
  (hr 183 0x6bea76b8e283641405a8566a15a02826c1471d6e57d60 182 i ||| (hr 183 0x3d0cf21611b7d1593d8b232cdefc1809ca89124169a2f5 1 i <<< 183),
   hr 183 0x232325e9c59ea7917ce5b8001da73e89e579a397a4c4c5 182 i ||| (hr 183 0x306ce237917f90c9392c770e0e6c58354258558c288f7f 182 i <<< 183))

def botRow (i : ℕ) : ℕ × ℕ :=
  (hr 183 0x7ef11431aa1a42ac1a367070ee349c9309fe89ec47360d 182 i ||| (hr 183 0x5cdcda163a61586e831a47ffe258c1761a865c685b3b3a 182 i <<< 183),
   hr 183 0x3d0cf21611b7d1593d8b232cdefc1809ca89124169a2f5 1 i ||| (hr 183 0x7941589471d7c9bebfa57a995ea5fd7d93eb8e291a829f 182 i <<< 183))

def rows0 : List (ℕ × ℕ) := (List.range 92).map topRow
def rows1 : List (ℕ × ℕ) := (List.range 91).map (fun i => topRow (i + 92))
def rows2 : List (ℕ × ℕ) := (List.range 92).map botRow
def rows3 : List (ℕ × ℕ) := (List.range 91).map (fun i => botRow (i + 92))
def rows : List (ℕ × ℕ) := (rows0 ++ rows1) ++ (rows2 ++ rows3)
def S0 : List (ℕ × ℕ) := rows0.map fsp
def S1 : List (ℕ × ℕ) := rows1.map fsp
def S2 : List (ℕ × ℕ) := rows2.map fsp
def S3 : List (ℕ × ℕ) := rows3.map fsp
def S : List (ℕ × ℕ) := (S0 ++ S1) ++ (S2 ++ S3)

theorem rows_len : rows.length = 366 := by decide +kernel

theorem S0_eq : rows0.map (sp 366) = S0 := by decide +kernel

theorem S1_eq : rows1.map (sp 366) = S1 := by decide +kernel

theorem S2_eq : rows2.map (sp 366) = S2 := by decide +kernel

theorem S3_eq : rows3.map (sp 366) = S3 := by decide +kernel

theorem S_eq : rows.map (sp 366) = S := by
  simp only [rows, S, List.map_append, S0_eq, S1_eq, S2_eq, S3_eq]

theorem S_len : S.length = 366 := by rw [← S_eq, List.length_map, rows_len]

def R (p q : ℕ × ℕ) : Bool := good 366 p q

theorem chunk0 : heads R (S.drop 0) 12 = true := by decide +kernel

theorem chunk1 : heads R (S.drop 12) 12 = true := by decide +kernel

theorem chunk2 : heads R (S.drop 24) 13 = true := by decide +kernel

theorem chunk3 : heads R (S.drop 37) 13 = true := by decide +kernel

theorem chunk4 : heads R (S.drop 50) 14 = true := by decide +kernel

theorem chunk5 : heads R (S.drop 64) 15 = true := by decide +kernel

theorem chunk6 : heads R (S.drop 79) 16 = true := by decide +kernel

theorem chunk7 : heads R (S.drop 95) 17 = true := by decide +kernel

theorem chunk8 : heads R (S.drop 112) 18 = true := by decide +kernel

theorem chunk9 : heads R (S.drop 130) 19 = true := by decide +kernel

theorem chunk10 : heads R (S.drop 149) 21 = true := by decide +kernel

theorem chunk11 : heads R (S.drop 170) 24 = true := by decide +kernel

theorem chunk12 : heads R (S.drop 194) 28 = true := by decide +kernel

theorem chunk13 : heads R (S.drop 222) 35 = true := by decide +kernel

theorem chunk14 : heads R (S.drop 257) 55 = true := by decide +kernel

theorem chunk15 : heads R (S.drop 312) 54 = true := by decide +kernel

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 366 S[i] S[k] = true := by
  have hi' : i < 366 := S_len ▸ hi
  by_cases h0 : i < 12
  · exact heads_spec R S 12 0 chunk0 i k hi hk (by omega) (by omega) hik
  by_cases h1 : i < 24
  · exact heads_spec R S 12 12 chunk1 i k hi hk (by omega) (by omega) hik
  by_cases h2 : i < 37
  · exact heads_spec R S 13 24 chunk2 i k hi hk (by omega) (by omega) hik
  by_cases h3 : i < 50
  · exact heads_spec R S 13 37 chunk3 i k hi hk (by omega) (by omega) hik
  by_cases h4 : i < 64
  · exact heads_spec R S 14 50 chunk4 i k hi hk (by omega) (by omega) hik
  by_cases h5 : i < 79
  · exact heads_spec R S 15 64 chunk5 i k hi hk (by omega) (by omega) hik
  by_cases h6 : i < 95
  · exact heads_spec R S 16 79 chunk6 i k hi hk (by omega) (by omega) hik
  by_cases h7 : i < 112
  · exact heads_spec R S 17 95 chunk7 i k hi hk (by omega) (by omega) hik
  by_cases h8 : i < 130
  · exact heads_spec R S 18 112 chunk8 i k hi hk (by omega) (by omega) hik
  by_cases h9 : i < 149
  · exact heads_spec R S 19 130 chunk9 i k hi hk (by omega) (by omega) hik
  by_cases h10 : i < 170
  · exact heads_spec R S 21 149 chunk10 i k hi hk (by omega) (by omega) hik
  by_cases h11 : i < 194
  · exact heads_spec R S 24 170 chunk11 i k hi hk (by omega) (by omega) hik
  by_cases h12 : i < 222
  · exact heads_spec R S 28 194 chunk12 i k hi hk (by omega) (by omega) hik
  by_cases h13 : i < 257
  · exact heads_spec R S 35 222 chunk13 i k hi hk (by omega) (by omega) hik
  by_cases h14 : i < 312
  · exact heads_spec R S 55 257 chunk14 i k hi hk (by omega) (by omega) hik
  exact heads_spec R S 54 312 chunk15 i k hi hk (by omega) (by omega) hik

/-- `BH(366, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 366) 4 M :=
  of_rows 366 (by norm_num) rows S rows_len S_eq pairs

end Cyc366


namespace Blk378
open ButsonHadamardMatrix ButsonH2Checker

def rep378 : ℕ := 0x200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001

def blkRow (a b : ℕ) : List (ℕ × ℕ) :=
  (List.range 21).map (fun i => (hrm 21 rep378 a i, hrm 21 rep378 b i))

def rows0 : List (ℕ × ℕ) :=
  blkRow 0x335acce805c7402e194a60ca532652988bfd1c5fe8cca530652997402e3a01722ff479ad677402e194a6335acce805c 0x22ff4665298cd6b3ba01722ff4717fa33294ce6b59a2ff46e805c3294c994a64ca53317fa3cd6b3c5fe8dd00b865298 ++
  blkRow 0x1d00b8e805ccd6b3194a64ca530652988bfd1994a622ff46e805c7402e194a6735acee805c8bfd1e6b599d00b865298 0xca5319ad678bfd1c5fe8e2ff46e805ccd6b345fe8cca532652993294cba01722ff479ad673294cba0170ca53117fa3 ++
  blkRow 0x1d00b99ad667402e194a60ca530652993294c45fe8e2ff46e805c3294cba0171d00b917fa3cd6b3ba0170ca5319ad66 0x335acf17fa33294c45fe8dd00b917fa38bfd1994a6735acc652997402e194a6735ace652998bfd1994a622ff46e805c ++
  blkRow 0xca530652993294c45fe8e2ff4665298cd6b33a0171d00b917fa3cd6b3ba0170ca5319ad667402e194a65d00b8e805c 0x1d00b917fa38bfd1994a6735acd17fa38bfd1994a6335ace652998bfd1e6b59e2ff46e805c3294c3a0170ca53265299 ++
  blkRow 0xca532652983294c45fe8cca53117fa37402e3a017335acd9ad677402e45fe8f35acce805c3294c3a0171d00b865299 0x22ff4717fa37402e66b59a2ff46652993294c66b59e2ff4717fa3cd6b3994a65d00b8652988bfd1994a64ca532e805c

def rows1 : List (ℕ × ℕ) :=
  blkRow 0xca530652983294c994a622ff4717fa37402e66b599d00b8e805c8bfd1e6b59dd00b865298cd6b33a0170ca532e805c 0x22ff46e805c8bfd1c5fe8cca5339ad66cd6b3c5fe8cca5319ad673294cc5fe8cca53117fa37402e194a65d00b865299 ++
  blkRow 0x22ff4717fa33294c66b599d00b8e805c3294c194a64ca53065298cd6b33a0170ca532e805c7402e45fe8f35acee805c 0xca5339ad668bfd1c5fe8cca5319ad677402e45fe8e2ff4717fa37402e194a61d00b8652993294c994a662ff479ad67 ++
  blkRow 0x22ff46652988bfd1ba0171d00b99ad663294c994a60ca5319ad667402e194a61d00b8e805c3294ce6b59dd00b917fa3 0x335acd17fa33294c994a6335acf17fa38bfd1c5fe8dd00b8e805c3294c45fe8cca532652997402e45fe8f35ace65299 ++
  blkRow 0xca53117fa38bfd1ba017335acce805c3294c194a60ca532e805c3294c66b599d00b8652997402e3a01722ff479ad67 0x22ff4665299cd6b366b59e2ff46652988bfd1ba01722ff46652988bfd1ba0170ca532e805c3294ce6b59cca53317fa3

def rows2 : List (ℕ × ℕ) :=
  blkRow 0x1d00b99ad663294c66b59a2ff479ad668bfd1ba017335acf17fa37402e45fe8cca53117fa3cd6b3e6b598ca53317fa3 0xca530e805c8bfd1c5fe8f35acd17fa33294ce6b59e2ff46652993294c194a61d00b99ad667402e45fe8e2ff4665298 ++
  blkRow 0x335acc652987402e45fe8f35acd9ad667402e66b59e2ff46e805c8bfd1c5fe8e2ff479ad673294c194a662ff479ad66 0x1d00b917fa33294c66b59a2ff4717fa3cd6b3c5fe8cca532652983294c194a6735acce805c7402e45fe8cca53117fa3 ++
  blkRow 0xca530e805ccd6b366b59b35acd17fa3cd6b3c5fe8dd00b917fa38bfd1ba017335ace652988bfd1c5fe8f35acc65299 0x22ff46652987402e45fe8e2ff479ad668bfd1994a6735ace652983294c994a61d00b8e805ccd6b3194a622ff4717fa3 ++
  blkRow 0x335acd17fa3cd6b345fe8dd00b99ad677402e66b598ca530652988bfd1e6b59f35acc652998bfd1c5fe8dd00b917fa3 0x22ff479ad668bfd1994a6735acf17fa33294c3a01722ff46e805ccd6b33a01722ff4717fa33294c194a64ca53065298 ++
  blkRow 0x22ff479ad66cd6b33a017335acf17fa3cd6b3194a61d00b917fa3cd6b3994a60ca53317fa3cd6b33a01722ff4717fa3 0x335acd17fa38bfd1e6b59e2ff46652997402e45fe8cca5319ad667402e3a01722ff46652988bfd1994a60ca53065299

def rows3 : List (ℕ × ℕ) :=
  blkRow 0x335acd9ad668bfd1e6b59e2ff46e805c3294c3a017335acd9ad673294c45fe8e2ff479ad663294cc5fe8e2ff46e805c 0x22ff4717fa3cd6b345fe8cca5339ad678bfd1994a61d00b8e805c7402e66b598ca53117fa38bfd1994a60ca53265298 ++
  blkRow 0x22ff46e805ccd6b3ba017335acc65298cd6b345fe8f35acd9ad663294cc5fe8e2ff46e805c8bfd1994a622ff479ad67 0xca5339ad678bfd1994a61d00b917fa38bfd1e6b59a2ff4717fa38bfd1994a60ca532652983294c3a017335acce805c ++
  blkRow 0x1d00b99ad678bfd1e6b598ca530e805c8bfd1e6b59b35acc652998bfd1e6b599d00b917fa38bfd1c5fe8f35ace65298 0x335acf17fa33294cba01722ff4665298cd6b345fe8e2ff4717fa33294c45fe8cca530652983294ce6b599d00b8e805c ++
  blkRow 0x335acf17fa37402e194a61d00b99ad66cd6b366b59a2ff4717fa3cd6b3194a662ff4717fa37402e66b59cca53117fa3 0x22ff4665299cd6b3c5fe8cca530e805c8bfd1c5fe8f35acc652988bfd1c5fe8cca530652993294c3a0171d00b99ad66

def rows : List (ℕ × ℕ) := (rows0 ++ rows1) ++ (rows2 ++ rows3)
def S0 : List (ℕ × ℕ) := rows0.map fsp
def S1 : List (ℕ × ℕ) := rows1.map fsp
def S2 : List (ℕ × ℕ) := rows2.map fsp
def S3 : List (ℕ × ℕ) := rows3.map fsp
def S : List (ℕ × ℕ) := (S0 ++ S1) ++ (S2 ++ S3)

theorem rows_len : rows.length = 378 := by decide +kernel

theorem S0_eq : rows0.map (sp 378) = S0 := by decide +kernel

theorem S1_eq : rows1.map (sp 378) = S1 := by decide +kernel

theorem S2_eq : rows2.map (sp 378) = S2 := by decide +kernel

theorem S3_eq : rows3.map (sp 378) = S3 := by decide +kernel

theorem S_eq : rows.map (sp 378) = S := by
  simp only [rows, S, List.map_append, S0_eq, S1_eq, S2_eq, S3_eq]

theorem S_len : S.length = 378 := by rw [← S_eq, List.length_map, rows_len]

def R (p q : ℕ × ℕ) : Bool := good 378 p q

theorem chunk0 : heads R (S.drop 0) 12 = true := by decide +kernel

theorem chunk1 : heads R (S.drop 12) 12 = true := by decide +kernel

theorem chunk2 : heads R (S.drop 24) 12 = true := by decide +kernel

theorem chunk3 : heads R (S.drop 36) 13 = true := by decide +kernel

theorem chunk4 : heads R (S.drop 49) 13 = true := by decide +kernel

theorem chunk5 : heads R (S.drop 62) 14 = true := by decide +kernel

theorem chunk6 : heads R (S.drop 76) 15 = true := by decide +kernel

theorem chunk7 : heads R (S.drop 91) 16 = true := by decide +kernel

theorem chunk8 : heads R (S.drop 107) 17 = true := by decide +kernel

theorem chunk9 : heads R (S.drop 124) 18 = true := by decide +kernel

theorem chunk10 : heads R (S.drop 142) 19 = true := by decide +kernel

theorem chunk11 : heads R (S.drop 161) 21 = true := by decide +kernel

theorem chunk12 : heads R (S.drop 182) 24 = true := by decide +kernel

theorem chunk13 : heads R (S.drop 206) 28 = true := by decide +kernel

theorem chunk14 : heads R (S.drop 234) 35 = true := by decide +kernel

theorem chunk15 : heads R (S.drop 269) 55 = true := by decide +kernel

theorem chunk16 : heads R (S.drop 324) 54 = true := by decide +kernel

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 378 S[i] S[k] = true := by
  have hi' : i < 378 := S_len ▸ hi
  by_cases h0 : i < 12
  · exact heads_spec R S 12 0 chunk0 i k hi hk (by omega) (by omega) hik
  by_cases h1 : i < 24
  · exact heads_spec R S 12 12 chunk1 i k hi hk (by omega) (by omega) hik
  by_cases h2 : i < 36
  · exact heads_spec R S 12 24 chunk2 i k hi hk (by omega) (by omega) hik
  by_cases h3 : i < 49
  · exact heads_spec R S 13 36 chunk3 i k hi hk (by omega) (by omega) hik
  by_cases h4 : i < 62
  · exact heads_spec R S 13 49 chunk4 i k hi hk (by omega) (by omega) hik
  by_cases h5 : i < 76
  · exact heads_spec R S 14 62 chunk5 i k hi hk (by omega) (by omega) hik
  by_cases h6 : i < 91
  · exact heads_spec R S 15 76 chunk6 i k hi hk (by omega) (by omega) hik
  by_cases h7 : i < 107
  · exact heads_spec R S 16 91 chunk7 i k hi hk (by omega) (by omega) hik
  by_cases h8 : i < 124
  · exact heads_spec R S 17 107 chunk8 i k hi hk (by omega) (by omega) hik
  by_cases h9 : i < 142
  · exact heads_spec R S 18 124 chunk9 i k hi hk (by omega) (by omega) hik
  by_cases h10 : i < 161
  · exact heads_spec R S 19 142 chunk10 i k hi hk (by omega) (by omega) hik
  by_cases h11 : i < 182
  · exact heads_spec R S 21 161 chunk11 i k hi hk (by omega) (by omega) hik
  by_cases h12 : i < 206
  · exact heads_spec R S 24 182 chunk12 i k hi hk (by omega) (by omega) hik
  by_cases h13 : i < 234
  · exact heads_spec R S 28 206 chunk13 i k hi hk (by omega) (by omega) hik
  by_cases h14 : i < 269
  · exact heads_spec R S 35 234 chunk14 i k hi hk (by omega) (by omega) hik
  by_cases h15 : i < 324
  · exact heads_spec R S 55 269 chunk15 i k hi hk (by omega) (by omega) hik
  exact heads_spec R S 54 324 chunk16 i k hi hk (by omega) (by omega) hik

/-- `BH(378, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 378) 4 M :=
  of_rows 378 (by norm_num) rows S rows_len S_eq pairs

end Blk378


namespace Cyc382
open ButsonHadamardMatrix ButsonH2Checker

def topRow (i : ℕ) : ℕ × ℕ :=
  (hr 191 0x7de24639170ac3d90eb23426642c4d709bc350e89c6247be 190 i ||| (hr 191 0x1ead42087e3682889694d2ea89ba1cd433e5df4930200d70 1 i <<< 191),
   hr 191 0x3e4235bb1a3e8b3f5072418421824e0afcd17c58ddac427c 190 i ||| (hr 191 0x40e267a32d4c49157dac053fd0add2d9ef28a2308e592a8d 190 i <<< 191))

def botRow (i : ℕ) : ℕ × ℕ :=
  (hr 191 0x31549a710c4514f79b4bb50bfca035bea89232b4c5e64703 190 i ||| (hr 191 0x41bdca44e5c174c0af8dbe7bde7db1f5032e83a72253bd83 190 i <<< 191),
   hr 191 0x1ead42087e3682889694d2ea89ba1cd433e5df4930200d70 1 i ||| (hr 191 0x21db9c6e8f53c26f14dcbd99bd3b28f643caf17639db841 190 i <<< 191))

def rows0 : List (ℕ × ℕ) := (List.range 96).map topRow
def rows1 : List (ℕ × ℕ) := (List.range 95).map (fun i => topRow (i + 96))
def rows2 : List (ℕ × ℕ) := (List.range 96).map botRow
def rows3 : List (ℕ × ℕ) := (List.range 95).map (fun i => botRow (i + 96))
def rows : List (ℕ × ℕ) := (rows0 ++ rows1) ++ (rows2 ++ rows3)
def S0 : List (ℕ × ℕ) := rows0.map fsp
def S1 : List (ℕ × ℕ) := rows1.map fsp
def S2 : List (ℕ × ℕ) := rows2.map fsp
def S3 : List (ℕ × ℕ) := rows3.map fsp
def S : List (ℕ × ℕ) := (S0 ++ S1) ++ (S2 ++ S3)

theorem rows_len : rows.length = 382 := by decide +kernel

theorem S0_eq : rows0.map (sp 382) = S0 := by decide +kernel

theorem S1_eq : rows1.map (sp 382) = S1 := by decide +kernel

theorem S2_eq : rows2.map (sp 382) = S2 := by decide +kernel

theorem S3_eq : rows3.map (sp 382) = S3 := by decide +kernel

theorem S_eq : rows.map (sp 382) = S := by
  simp only [rows, S, List.map_append, S0_eq, S1_eq, S2_eq, S3_eq]

theorem S_len : S.length = 382 := by rw [← S_eq, List.length_map, rows_len]

def R (p q : ℕ × ℕ) : Bool := good 382 p q

theorem chunk0 : heads R (S.drop 0) 11 = true := by decide +kernel

theorem chunk1 : heads R (S.drop 11) 12 = true := by decide +kernel

theorem chunk2 : heads R (S.drop 23) 12 = true := by decide +kernel

theorem chunk3 : heads R (S.drop 35) 13 = true := by decide +kernel

theorem chunk4 : heads R (S.drop 48) 13 = true := by decide +kernel

theorem chunk5 : heads R (S.drop 61) 14 = true := by decide +kernel

theorem chunk6 : heads R (S.drop 75) 15 = true := by decide +kernel

theorem chunk7 : heads R (S.drop 90) 15 = true := by decide +kernel

theorem chunk8 : heads R (S.drop 105) 16 = true := by decide +kernel

theorem chunk9 : heads R (S.drop 121) 17 = true := by decide +kernel

theorem chunk10 : heads R (S.drop 138) 19 = true := by decide +kernel

theorem chunk11 : heads R (S.drop 157) 21 = true := by decide +kernel

theorem chunk12 : heads R (S.drop 178) 23 = true := by decide +kernel

theorem chunk13 : heads R (S.drop 201) 26 = true := by decide +kernel

theorem chunk14 : heads R (S.drop 227) 32 = true := by decide +kernel

theorem chunk15 : heads R (S.drop 259) 45 = true := by decide +kernel

theorem chunk16 : heads R (S.drop 304) 78 = true := by decide +kernel

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 382 S[i] S[k] = true := by
  have hi' : i < 382 := S_len ▸ hi
  by_cases h0 : i < 11
  · exact heads_spec R S 11 0 chunk0 i k hi hk (by omega) (by omega) hik
  by_cases h1 : i < 23
  · exact heads_spec R S 12 11 chunk1 i k hi hk (by omega) (by omega) hik
  by_cases h2 : i < 35
  · exact heads_spec R S 12 23 chunk2 i k hi hk (by omega) (by omega) hik
  by_cases h3 : i < 48
  · exact heads_spec R S 13 35 chunk3 i k hi hk (by omega) (by omega) hik
  by_cases h4 : i < 61
  · exact heads_spec R S 13 48 chunk4 i k hi hk (by omega) (by omega) hik
  by_cases h5 : i < 75
  · exact heads_spec R S 14 61 chunk5 i k hi hk (by omega) (by omega) hik
  by_cases h6 : i < 90
  · exact heads_spec R S 15 75 chunk6 i k hi hk (by omega) (by omega) hik
  by_cases h7 : i < 105
  · exact heads_spec R S 15 90 chunk7 i k hi hk (by omega) (by omega) hik
  by_cases h8 : i < 121
  · exact heads_spec R S 16 105 chunk8 i k hi hk (by omega) (by omega) hik
  by_cases h9 : i < 138
  · exact heads_spec R S 17 121 chunk9 i k hi hk (by omega) (by omega) hik
  by_cases h10 : i < 157
  · exact heads_spec R S 19 138 chunk10 i k hi hk (by omega) (by omega) hik
  by_cases h11 : i < 178
  · exact heads_spec R S 21 157 chunk11 i k hi hk (by omega) (by omega) hik
  by_cases h12 : i < 201
  · exact heads_spec R S 23 178 chunk12 i k hi hk (by omega) (by omega) hik
  by_cases h13 : i < 227
  · exact heads_spec R S 26 201 chunk13 i k hi hk (by omega) (by omega) hik
  by_cases h14 : i < 259
  · exact heads_spec R S 32 227 chunk14 i k hi hk (by omega) (by omega) hik
  by_cases h15 : i < 304
  · exact heads_spec R S 45 259 chunk15 i k hi hk (by omega) (by omega) hik
  exact heads_spec R S 78 304 chunk16 i k hi hk (by omega) (by omega) hik

/-- `BH(382, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 382) 4 M :=
  of_rows 382 (by norm_num) rows S rows_len S_eq pairs

end Cyc382


namespace Miyamoto386
open ButsonHadamardMatrix ButsonH2Checker

def mask193 : ℕ := 0x1ffffffffffffffffffffffffffffffffffffffffffffffff

def mirror (r : ℕ × ℕ) : ℕ × ℕ :=
  ((r.1 >>> 193) ||| ((mask193 - (r.2 &&& mask193)) <<< 193),
   (r.2 >>> 193) ||| ((mask193 - (r.1 &&& mask193)) <<< 193))

def rows0 : List (ℕ × ℕ) := [
  (0x0, 0x1fffffffffffffffffffffffffffffffffffffffffffffffe),
  (0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa95556aaa819878186199fe607f86180787f9e7807e60199e79f8799f8, 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa95556aaa99e7e7f87e001819fe00667861e66007f9818007e1fe7e79d),
  (0x15555555555555555555555555555555555555556aaa9555419878186199fe607f86180787f9e7807e60199e79f8799f8, 0x15555555555555555555555555555555555555556aaa955559e7e7f87e001819fe00667861e66007f9818007e1fe7e79b),
  (0x1999999999999999999999999999999999999999a666599980661e0618667f981fe18601e1fe79e01f9806679e7e1e67e, 0x1999999999999999999999999999999999999999a6665999879f9fe1f8006067f80199e18799801fe606001f87f9f9e77),
  (0x26666666666666666666666666666666666666665999a66640661e0618667f981fe18601e1fe79e01f9806679e7e1e67e, 0x26666666666666666666666666666666666666665999a666479f9fe1f8006067f80199e18799801fe606001f87f9f9e6f),
  (0x1696969696969696969696969696969696969696a96956969819878186199fe607f86180787f9e7807e60199e79f8799e, 0x1696969696969696969696969696969696969696a96956969e7e7f87e001819fe00667861e66007f9818007e1fe7e79d9),
  (0x29696969696969696969696969696969696969695696a9695819878186199fe607f86180787f9e7807e60199e79f8799e, 0x29696969696969696969696969696969696969695696a9695e7e7f87e001819fe00667861e66007f9818007e1fe7e79b9),
  (0x25a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a59a5a65a59e0661e0618667f981fe18601e1fe79e01f9806679e7e1e66, 0x25a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a59a5a65a599f9fe1f8006067f80199e18799801fe606001f87f9f9e767),
  (0x1a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a65a59a5a5e0661e0618667f981fe18601e1fe79e01f9806679e7e1e66, 0x1a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a65a59a5a59f9fe1f8006067f80199e18799801fe606001f87f9f9e6e7),
  (0x156a956a956a956a956a956a956a956a956a956aaa95556a9f819878186199fe607f86180787f9e7807e60199e79f8798, 0x156a956a956a956a956a956a956a956a956a956aaa95556a87e7f87e001819fe00667861e66007f9818007e1fe7e79d9f),
  (0x2a956a956a956a956a956a956a956a956a956a95556aaa955f819878186199fe607f86180787f9e7807e60199e79f8798, 0x2a956a956a956a956a956a956a956a956a956a95556aaa9547e7f87e001819fe00667861e66007f9818007e1fe7e79b9f),
  (0x2659a659a659a659a659a659a659a659a659a65999a6665987e0661e0618667f981fe18601e1fe79e01f9806679e7e1e6, 0x2659a659a659a659a659a659a659a659a659a65999a666599f9fe1f8006067f80199e18799801fe606001f87f9f9e7679),
  (0x19a659a659a659a659a659a659a659a659a659a6665999a647e0661e0618667f981fe18601e1fe79e01f9806679e7e1e6, 0x19a659a659a659a659a659a659a659a659a659a6665999a65f9fe1f8006067f80199e18799801fe606001f87f9f9e6e79),
  (0x2956a956a956a956a956a956a956a956a956a95696a9695699f819878186199fe607f86180787f9e7807e60199e79f878, 0x2956a956a956a956a956a956a956a956a956a95696a969569e7f87e001819fe00667861e66007f9818007e1fe7e79d9e7),
  (0x16a956a956a956a956a956a956a956a956a956a9695696a959f819878186199fe607f86180787f9e7807e60199e79f878, 0x16a956a956a956a956a956a956a956a956a956a9695696a95e7f87e001819fe00667861e66007f9818007e1fe7e79b9e7),
  (0x1a659a659a659a659a659a659a659a659a659a65a59a5a65867e0661e0618667f981fe18601e1fe79e01f9806679e7e1e, 0x1a659a659a659a659a659a659a659a659a659a65a59a5a6599fe1f8006067f80199e18799801fe606001f87f9f9e7679f),
  (0x259a659a659a659a659a659a659a659a659a659a5a65a59a467e0661e0618667f981fe18601e1fe79e01f9806679e7e1e, 0x259a659a659a659a659a659a659a659a659a659a5a65a59a59fe1f8006067f80199e18799801fe606001f87f9f9e6e79f),
  (0x15556aaa95556aaa95556aaa95556aaa95556aaa95555555599f819878186199fe607f86180787f9e7807e60199e79f86, 0x15556aaa95556aaa95556aaa95556aaa95556aaa9555555547f87e001819fe00667861e66007f9818007e1fe7e79d9e7f),
  (0x2aaa95556aaa95556aaa95556aaa95556aaa95556aaaaaaa999f819878186199fe607f86180787f9e7807e60199e79f86, 0x2aaa95556aaa95556aaa95556aaa95556aaa95556aaaaaaa87f87e001819fe00667861e66007f9818007e1fe7e79b9e7f),
  (0x26665999a6665999a6665999a6665999a6665999a66666665e67e0661e0618667f981fe18601e1fe79e01f9806679e7e0, 0x26665999a6665999a6665999a6665999a6665999a66666665fe1f8006067f80199e18799801fe606001f87f9f9e7679f9),
  (0x1999a6665999a6665999a6665999a6665999a666599999999e67e0661e0618667f981fe18601e1fe79e01f9806679e7e0, 0x1999a6665999a6665999a6665999a6665999a666599999999fe1f8006067f80199e18799801fe606001f87f9f9e6e79f9),
  (0x29695696a9695696a9695696a9695696a9695696a96969694799f819878186199fe607f86180787f9e7807e60199e79f8, 0x29695696a9695696a9695696a9695696a9695696a96969695f87e001819fe00667861e66007f9818007e1fe7e79d9e7e7),
  (0x1696a9695696a9695696a9695696a9695696a969569696968799f819878186199fe607f86180787f9e7807e60199e79f8, 0x1696a9695696a9695696a9695696a9695696a969569696969f87e001819fe00667861e66007f9818007e1fe7e79b9e7e7),
  (0x1a5a65a59a5a65a59a5a65a59a5a65a59a5a65a59a5a5a5a41e67e0661e0618667f981fe18601e1fe79e01f9806679e7e, 0x1a5a65a59a5a65a59a5a65a59a5a65a59a5a65a59a5a5a5a5e1f8006067f80199e18799801fe606001f87f9f9e7679f9f),
  (0x25a59a5a65a59a5a65a59a5a65a59a5a65a59a5a65a5a5a581e67e0661e0618667f981fe18601e1fe79e01f9806679e7e, 0x25a59a5a65a59a5a65a59a5a65a59a5a65a59a5a65a5a5a59e1f8006067f80199e18799801fe606001f87f9f9e6e79f9f),
  (0x2a95556aaa95556aaa95556aaa95556aaa95556aaa956a9558799f819878186199fe607f86180787f9e7807e60199e79e, 0x2a95556aaa95556aaa95556aaa95556aaa95556aaa956a95587e001819fe00667861e66007f9818007e1fe7e79d9e7e7f),
  (0x156aaa95556aaa95556aaa95556aaa95556aaa95556a956a98799f819878186199fe607f86180787f9e7807e60199e79e, 0x156aaa95556aaa95556aaa95556aaa95556aaa95556a956a987e001819fe00667861e66007f9818007e1fe7e79b9e7e7f),
  (0x19a6665999a6665999a6665999a6665999a6665999a659a65e1e67e0661e0618667f981fe18601e1fe79e01f9806679e6, 0x19a6665999a6665999a6665999a6665999a6665999a659a641f8006067f80199e18799801fe606001f87f9f9e7679f9ff),
  (0x265999a6665999a6665999a6665999a6665999a66659a6599e1e67e0661e0618667f981fe18601e1fe79e01f9806679e6, 0x265999a6665999a6665999a6665999a6665999a66659a65981f8006067f80199e18799801fe606001f87f9f9e6e79f9ff),
  (0x16a9695696a9695696a9695696a9695696a9695696a956a95f8799f819878186199fe607f86180787f9e7807e60199e78, 0x16a9695696a9695696a9695696a9695696a9695696a956a947e001819fe00667861e66007f9818007e1fe7e79d9e7e7f9),
  (0x295696a9695696a9695696a9695696a9695696a96956a9569f8799f819878186199fe607f86180787f9e7807e60199e78, 0x295696a9695696a9695696a9695696a9695696a96956a95687e001819fe00667861e66007f9818007e1fe7e79b9e7e7f9),
  (0x259a5a65a59a5a65a59a5a65a59a5a65a59a5a65a59a659a47e1e67e0661e0618667f981fe18601e1fe79e01f9806679e, 0x259a5a65a59a5a65a59a5a65a59a5a65a59a5a65a59a659a5f8006067f80199e18799801fe606001f87f9f9e7679f9fe1),
  (0x1a65a59a5a65a59a5a65a59a5a65a59a5a65a59a5a659a6587e1e67e0661e0618667f981fe18601e1fe79e01f9806679e, 0x1a65a59a5a65a59a5a65a59a5a65a59a5a65a59a5a659a659f8006067f80199e18799801fe606001f87f9f9e6e79f9fe1),
  (0x2aaaaaaa95555555555555556aaaaaaa95556aaaaaaaaaaa99f8799f819878186199fe607f86180787f9e7807e60199e6, 0x2aaaaaaa95555555555555556aaaaaaa95556aaaaaaaaaaa9e001819fe00667861e66007f9818007e1fe7e79d9e7e7f87),
  (0x155555556aaaaaaaaaaaaaaa955555556aaa95555555555559f8799f819878186199fe607f86180787f9e7807e60199e6, 0x155555556aaaaaaaaaaaaaaa955555556aaa9555555555555e001819fe00667861e66007f9818007e1fe7e79b9e7e7f87),
  (0x19999999a66666666666666659999999a6665999999999999e7e1e67e0661e0618667f981fe18601e1fe79e01f9806678, 0x19999999a66666666666666659999999a66659999999999998006067f80199e18799801fe606001f87f9f9e7679f9fe1f),
  (0x266666665999999999999999a66666665999a666666666665e7e1e67e0661e0618667f981fe18601e1fe79e01f9806678, 0x266666665999999999999999a66666665999a6666666666658006067f80199e18799801fe606001f87f9f9e6e79f9fe1f),
  (0x16969696a96969696969696956969696a969569696969696879f8799f819878186199fe607f86180787f9e7807e60199e, 0x16969696a96969696969696956969696a9695696969696968001819fe00667861e66007f9818007e1fe7e79d9e7e7f87f),
  (0x296969695696969696969696a96969695696a96969696969479f8799f819878186199fe607f86180787f9e7807e60199e, 0x296969695696969696969696a96969695696a969696969694001819fe00667861e66007f9818007e1fe7e79b9e7e7f87f),
  (0x25a5a5a59a5a5a5a5a5a5a5a65a5a5a59a5a65a5a5a5a5a599e7e1e67e0661e0618667f981fe18601e1fe79e01f980666, 0x25a5a5a59a5a5a5a5a5a5a5a65a5a5a59a5a65a5a5a5a5a58006067f80199e18799801fe606001f87f9f9e7679f9fe1f9),
  (0x1a5a5a5a65a5a5a5a5a5a5a59a5a5a5a65a59a5a5a5a5a5a59e7e1e67e0661e0618667f981fe18601e1fe79e01f980666, 0x1a5a5a5a65a5a5a5a5a5a5a59a5a5a5a65a59a5a5a5a5a5a4006067f80199e18799801fe606001f87f9f9e6e79f9fe1f9),
  (0x156a956aaa956a956a956a95556a956aaa95556a956a956a9e79f8799f819878186199fe607f86180787f9e7807e60198, 0x156a956aaa956a956a956a95556a956aaa95556a956a956a801819fe00667861e66007f9818007e1fe7e79d9e7e7f87e1),
  (0x2a956a95556a956a956a956aaa956a95556aaa956a956a955e79f8799f819878186199fe607f86180787f9e7807e60198, 0x2a956a95556a956a956a956aaa956a95556aaa956a956a95401819fe00667861e66007f9818007e1fe7e79b9e7e7f87e1),
  (0x2659a65999a659a659a659a66659a65999a66659a659a659879e7e1e67e0661e0618667f981fe18601e1fe79e01f98066, 0x2659a65999a659a659a659a66659a65999a66659a659a659806067f80199e18799801fe606001f87f9f9e7679f9fe1f81),
  (0x19a659a66659a659a659a65999a659a6665999a659a659a6479e7e1e67e0661e0618667f981fe18601e1fe79e01f98066, 0x19a659a66659a659a659a65999a659a6665999a659a659a6406067f80199e18799801fe606001f87f9f9e6e79f9fe1f81),
  (0x2956a95696a956a956a956a96956a95696a96956a956a95699e79f8799f819878186199fe607f86180787f9e7807e6018, 0x2956a95696a956a956a956a96956a95696a96956a956a95681819fe00667861e66007f9818007e1fe7e79d9e7e7f87e01),
  (0x16a956a96956a956a956a95696a956a9695696a956a956a959e79f8799f819878186199fe607f86180787f9e7807e6018, 0x16a956a96956a956a956a95696a956a9695696a956a956a941819fe00667861e66007f9818007e1fe7e79b9e7e7f87e01),
  (0x1a659a65a59a659a659a659a5a659a65a59a5a659a659a658679e7e1e67e0661e0618667f981fe18601e1fe79e01f9806, 0x1a659a65a59a659a659a659a5a659a65a59a5a659a659a6586067f80199e18799801fe606001f87f9f9e7679f9fe1f801),
  (0x259a659a5a659a659a659a65a59a659a5a65a59a659a659a4679e7e1e67e0661e0618667f981fe18601e1fe79e01f9806, 0x259a659a5a659a659a659a65a59a659a5a65a59a659a659a46067f80199e18799801fe606001f87f9f9e6e79f9fe1f801),
  (0x15556aaaaaaa95556aaa955555556aaa9555555555556aaa999e79f8799f819878186199fe607f86180787f9e7807e600, 0x15556aaaaaaa95556aaa955555556aaa9555555555556aaa9819fe00667861e66007f9818007e1fe7e79d9e7e7f87e001),
  (0x2aaa955555556aaa95556aaaaaaa95556aaaaaaaaaaa9555599e79f8799f819878186199fe607f86180787f9e7807e600, 0x2aaa955555556aaa95556aaaaaaa95556aaaaaaaaaaa95555819fe00667861e66007f9818007e1fe7e79b9e7e7f87e001),
  (0x266659999999a6665999a66666665999a66666666666599986679e7e1e67e0661e0618667f981fe18601e1fe79e01f980, 0x266659999999a6665999a66666665999a6666666666659998067f80199e18799801fe606001f87f9f9e7679f9fe1f8007),
  (0x1999a66666665999a66659999999a666599999999999a66646679e7e1e67e0661e0618667f981fe18601e1fe79e01f980, 0x1999a66666665999a66659999999a666599999999999a6664067f80199e18799801fe606001f87f9f9e6e79f9fe1f8007),
  (0x296956969696a9695696a96969695696a9696969696956968199e79f8799f819878186199fe607f86180787f9e7807e60, 0x296956969696a9695696a96969695696a969696969695696819fe00667861e66007f9818007e1fe7e79d9e7e7f87e0019),
  (0x1696a96969695696a96956969696a969569696969696a9694199e79f8799f819878186199fe607f86180787f9e7807e60, 0x1696a96969695696a96956969696a969569696969696a969419fe00667861e66007f9818007e1fe7e79b9e7e7f87e0019),
  (0x1a5a65a5a5a59a5a65a59a5a5a5a65a59a5a5a5a5a5a65a5806679e7e1e67e0661e0618667f981fe18601e1fe79e01f98, 0x1a5a65a5a5a59a5a65a59a5a5a5a65a59a5a5a5a5a5a65a5867f80199e18799801fe606001f87f9f9e7679f9fe1f80061),
  (0x25a59a5a5a5a65a59a5a65a5a5a59a5a65a5a5a5a5a59a5a406679e7e1e67e0661e0618667f981fe18601e1fe79e01f98, 0x25a59a5a5a5a65a59a5a65a5a5a59a5a65a5a5a5a5a59a5a467f80199e18799801fe606001f87f9f9e6e79f9fe1f80061),
  (0x2a95556a956aaa95556aaa956a95556aaa956a956a95556a80199e79f8799f819878186199fe607f86180787f9e7807e6, 0x2a95556a956aaa95556aaa956a95556aaa956a956a95556a99fe00667861e66007f9818007e1fe7e79d9e7e7f87e00181),
  (0x156aaa956a95556aaa95556a956aaa95556a956a956aaa9540199e79f8799f819878186199fe607f86180787f9e7807e6, 0x156aaa956a95556aaa95556a956aaa95556a956a956aaa9559fe00667861e66007f9818007e1fe7e79b9e7e7f87e00181),
  (0x19a66659a65999a6665999a659a6665999a659a659a666599806679e7e1e67e0661e0618667f981fe18601e1fe79e01f8, 0x19a66659a65999a6665999a659a6665999a659a659a6665987f80199e18799801fe606001f87f9f9e7679f9fe1f800607),
  (0x265999a659a6665999a66659a65999a66659a659a65999a65806679e7e1e67e0661e0618667f981fe18601e1fe79e01f8, 0x265999a659a6665999a66659a65999a66659a659a65999a647f80199e18799801fe606001f87f9f9e6e79f9fe1f800607),
  (0x16a96956a95696a9695696a956a9695696a956a956a96956860199e79f8799f819878186199fe607f86180787f9e7807e, 0x16a96956a95696a9695696a956a9695696a956a956a969569fe00667861e66007f9818007e1fe7e79d9e7e7f87e001819),
  (0x295696a956a9695696a96956a95696a96956a956a95696a9460199e79f8799f819878186199fe607f86180787f9e7807e, 0x295696a956a9695696a96956a95696a96956a956a95696a95fe00667861e66007f9818007e1fe7e79b9e7e7f87e001819),
  (0x259a5a659a65a59a5a65a59a659a5a65a59a659a659a5a6599806679e7e1e67e0661e0618667f981fe18601e1fe79e01e, 0x259a5a659a65a59a5a65a59a659a5a65a59a659a659a5a659f80199e18799801fe606001f87f9f9e7679f9fe1f8006067),
  (0x1a65a59a659a5a65a59a5a659a65a59a5a659a659a65a59a59806679e7e1e67e0661e0618667f981fe18601e1fe79e01e, 0x1a65a59a659a5a65a59a5a659a65a59a5a659a659a65a59a5f80199e18799801fe606001f87f9f9e6e79f9fe1f8006067),
  (0x15555555555555556aaaaaaa95556aaaaaaaaaaaaaaaaaaa9e60199e79f8799f819878186199fe607f86180787f9e7806, 0x15555555555555556aaaaaaa95556aaaaaaaaaaaaaaaaaaa9e00667861e66007f9818007e1fe7e79d9e7e7f87e001819f),
  (0x2aaaaaaaaaaaaaaa955555556aaa955555555555555555555e60199e79f8799f819878186199fe607f86180787f9e7806, 0x2aaaaaaaaaaaaaaa955555556aaa955555555555555555555e00667861e66007f9818007e1fe7e79b9e7e7f87e001819f),
  (0x266666666666666659999999a666599999999999999999999f9806679e7e1e67e0661e0618667f981fe18601e1fe79e00, 0x266666666666666659999999a66659999999999999999999980199e18799801fe606001f87f9f9e7679f9fe1f8006067f),
  (0x1999999999999999a66666665999a66666666666666666665f9806679e7e1e67e0661e0618667f981fe18601e1fe79e00, 0x1999999999999999a66666665999a6666666666666666666580199e18799801fe606001f87f9f9e6e79f9fe1f8006067f),
  (0x296969696969696956969696a9695696969696969696969687e60199e79f8799f819878186199fe607f86180787f9e780, 0x296969696969696956969696a96956969696969696969696800667861e66007f9818007e1fe7e79d9e7e7f87e001819ff),
  (0x1696969696969696a96969695696a969696969696969696947e60199e79f8799f819878186199fe607f86180787f9e780, 0x1696969696969696a96969695696a9696969696969696969400667861e66007f9818007e1fe7e79b9e7e7f87e001819ff),
  (0x1a5a5a5a5a5a5a5a65a5a5a59a5a65a5a5a5a5a5a5a5a5a581f9806679e7e1e67e0661e0618667f981fe18601e1fe79e0, 0x1a5a5a5a5a5a5a5a65a5a5a59a5a65a5a5a5a5a5a5a5a5a580199e18799801fe606001f87f9f9e7679f9fe1f8006067f9),
  (0x25a5a5a5a5a5a5a59a5a5a5a65a59a5a5a5a5a5a5a5a5a5a41f9806679e7e1e67e0661e0618667f981fe18601e1fe79e0, 0x25a5a5a5a5a5a5a59a5a5a5a65a59a5a5a5a5a5a5a5a5a5a40199e18799801fe606001f87f9f9e6e79f9fe1f8006067f9),
  (0x2a956a956a956a95556a956aaa95556a956a956a956a956a807e60199e79f8799f819878186199fe607f86180787f9e78, 0x2a956a956a956a95556a956aaa95556a956a956a956a956a80667861e66007f9818007e1fe7e79d9e7e7f87e001819fe1),
  (0x156a956a956a956aaa956a95556aaa956a956a956a956a95407e60199e79f8799f819878186199fe607f86180787f9e78, 0x156a956a956a956aaa956a95556aaa956a956a956a956a9540667861e66007f9818007e1fe7e79b9e7e7f87e001819fe1),
  (0x19a659a659a659a66659a65999a66659a659a659a659a659801f9806679e7e1e67e0661e0618667f981fe18601e1fe79e, 0x19a659a659a659a66659a65999a66659a659a659a659a6598199e18799801fe606001f87f9f9e7679f9fe1f8006067f81),
  (0x2659a659a659a65999a659a6665999a659a659a659a659a6401f9806679e7e1e67e0661e0618667f981fe18601e1fe79e, 0x2659a659a659a65999a659a6665999a659a659a659a659a64199e18799801fe606001f87f9f9e6e79f9fe1f8006067f81),
  (0x16a956a956a956a96956a95696a96956a956a956a956a9569807e60199e79f8799f819878186199fe607f86180787f9e6, 0x16a956a956a956a96956a95696a96956a956a956a956a9568667861e66007f9818007e1fe7e79d9e7e7f87e001819fe01),
  (0x2956a956a956a95696a956a9695696a956a956a956a956a95807e60199e79f8799f819878186199fe607f86180787f9e6, 0x2956a956a956a95696a956a9695696a956a956a956a956a94667861e66007f9818007e1fe7e79b9e7e7f87e001819fe01),
  (0x259a659a659a659a5a659a65a59a5a659a659a659a659a659e01f9806679e7e1e67e0661e0618667f981fe18601e1fe78, 0x259a659a659a659a5a659a65a59a5a659a659a659a659a65999e18799801fe606001f87f9f9e7679f9fe1f8006067f801),
  (0x1a659a659a659a65a59a659a5a65a59a659a659a659a659a5e01f9806679e7e1e67e0661e0618667f981fe18601e1fe78, 0x1a659a659a659a65a59a659a5a65a59a659a659a659a659a599e18799801fe606001f87f9f9e6e79f9fe1f8006067f801),
  (0x2aaa95556aaa955555556aaa9555555555556aaa95556aaa87807e60199e79f8799f819878186199fe607f86180787f9e, 0x2aaa95556aaa955555556aaa9555555555556aaa95556aaa867861e66007f9818007e1fe7e79d9e7e7f87e001819fe007),
  (0x15556aaa95556aaaaaaa95556aaaaaaaaaaa95556aaa955547807e60199e79f8799f819878186199fe607f86180787f9e, 0x15556aaa95556aaaaaaa95556aaaaaaaaaaa95556aaa9555467861e66007f9818007e1fe7e79b9e7e7f87e001819fe007),
  (0x1999a6665999a66666665999a666666666665999a666599999e01f9806679e7e1e67e0661e0618667f981fe18601e1fe6, 0x1999a6665999a66666665999a666666666665999a666599999e18799801fe606001f87f9f9e7679f9fe1f8006067f8019),
  (0x26665999a66659999999a666599999999999a6665999a66659e01f9806679e7e1e67e0661e0618667f981fe18601e1fe6, 0x26665999a66659999999a666599999999999a6665999a66659e18799801fe606001f87f9f9e6e79f9fe1f8006067f8019),
  (0x1696a9695696a96969695696a969696969695696a96956969e7807e60199e79f8799f819878186199fe607f86180787f8, 0x1696a9695696a96969695696a969696969695696a969569687861e66007f9818007e1fe7e79d9e7e7f87e001819fe0067),
  (0x29695696a96956969696a969569696969696a9695696a9695e7807e60199e79f8799f819878186199fe607f86180787f8, 0x29695696a96956969696a969569696969696a9695696a96947861e66007f9818007e1fe7e79b9e7e7f87e001819fe0067),
  (0x25a59a5a65a59a5a5a5a65a59a5a5a5a5a5a65a59a5a65a5879e01f9806679e7e1e67e0661e0618667f981fe18601e1fe, 0x25a59a5a65a59a5a5a5a65a59a5a5a5a5a5a65a59a5a65a59e18799801fe606001f87f9f9e7679f9fe1f8006067f80199),
  (0x1a5a65a59a5a65a5a5a59a5a65a5a5a5a5a59a5a65a59a5a479e01f9806679e7e1e67e0661e0618667f981fe18601e1fe, 0x1a5a65a59a5a65a5a5a59a5a65a5a5a5a5a59a5a65a59a5a5e18799801fe606001f87f9f9e6e79f9fe1f8006067f80199),
  (0x156aaa95556aaa956a95556aaa956a956a95556aaa95556a99e7807e60199e79f8799f819878186199fe607f86180787e, 0x156aaa95556aaa956a95556aaa956a956a95556aaa95556a9861e66007f9818007e1fe7e79d9e7e7f87e001819fe00667),
  (0x2a95556aaa95556a956aaa95556a956a956aaa95556aaa9559e7807e60199e79f8799f819878186199fe607f86180787e, 0x2a95556aaa95556a956aaa95556a956a956aaa95556aaa955861e66007f9818007e1fe7e79b9e7e7f87e001819fe00667),
  (0x265999a6665999a659a6665999a659a659a6665999a666599e79e01f9806679e7e1e67e0661e0618667f981fe18601e1e, 0x265999a6665999a659a6665999a659a659a6665999a66659818799801fe606001f87f9f9e7679f9fe1f8006067f80199f),
  (0x19a6665999a66659a65999a66659a659a65999a6665999a65e79e01f9806679e7e1e67e0661e0618667f981fe18601e1e, 0x19a6665999a66659a65999a66659a659a65999a6665999a6418799801fe606001f87f9f9e6e79f9fe1f8006067f80199f),
  (0x295696a9695696a956a9695696a956a956a9695696a969569f9e7807e60199e79f8799f819878186199fe607f86180786, 0x295696a9695696a956a9695696a956a956a9695696a96956861e66007f9818007e1fe7e79d9e7e7f87e001819fe006679),
  (0x16a9695696a96956a95696a96956a956a95696a9695696a95f9e7807e60199e79f8799f819878186199fe607f86180786, 0x16a9695696a96956a95696a96956a956a95696a9695696a9461e66007f9818007e1fe7e79b9e7e7f87e001819fe006679),
  (0x1a65a59a5a65a59a659a5a65a59a659a659a5a65a59a5a659fe79e01f9806679e7e1e67e0661e0618667f981fe18601e0, 0x1a65a59a5a65a59a659a5a65a59a659a659a5a65a59a5a6598799801fe606001f87f9f9e7679f9fe1f8006067f80199e1),
  (0x259a5a65a59a5a659a65a59a5a659a659a65a59a5a65a59a5fe79e01f9806679e7e1e67e0661e0618667f981fe18601e0, 0x259a5a65a59a5a659a65a59a5a659a659a65a59a5a65a59a58799801fe606001f87f9f9e6e79f9fe1f8006067f80199e1)
]

def rows1 : List (ℕ × ℕ) := [
  (0x155555556aaaaaaa95556aaaaaaaaaaa955555556aaaaaaa87f9e7807e60199e79f8799f819878186199fe607f8618078, 0x155555556aaaaaaa95556aaaaaaaaaaa955555556aaaaaaa81e66007f9818007e1fe7e79d9e7e7f87e001819fe0066787),
  (0x2aaaaaaa955555556aaa9555555555556aaaaaaa9555555547f9e7807e60199e79f8799f819878186199fe607f8618078, 0x2aaaaaaa955555556aaa9555555555556aaaaaaa9555555541e66007f9818007e1fe7e79b9e7e7f87e001819fe0066787),
  (0x2666666659999999a666599999999999a66666665999999981fe79e01f9806679e7e1e67e0661e0618667f981fe18601e, 0x2666666659999999a666599999999999a6666666599999998799801fe606001f87f9f9e7679f9fe1f8006067f80199e19),
  (0x19999999a66666665999a6666666666659999999a666666641fe79e01f9806679e7e1e67e0661e0618667f981fe18601e, 0x19999999a66666665999a6666666666659999999a66666664799801fe606001f87f9f9e6e79f9fe1f8006067f80199e19),
  (0x2969696956969696a969569696969696a969696956969696987f9e7807e60199e79f8799f819878186199fe607f861806, 0x2969696956969696a969569696969696a9696969569696969e66007f9818007e1fe7e79d9e7e7f87e001819fe00667861),
  (0x16969696a96969695696a9696969696956969696a9696969587f9e7807e60199e79f8799f819878186199fe607f861806, 0x16969696a96969695696a9696969696956969696a96969695e66007f9818007e1fe7e79b9e7e7f87e001819fe00667861),
  (0x1a5a5a5a65a5a5a59a5a65a5a5a5a5a59a5a5a5a65a5a5a59e1fe79e01f9806679e7e1e67e0661e0618667f981fe18600, 0x1a5a5a5a65a5a5a59a5a65a5a5a5a5a59a5a5a5a65a5a5a5999801fe606001f87f9f9e7679f9fe1f8006067f80199e187),
  (0x25a5a5a59a5a5a5a65a59a5a5a5a5a5a65a5a5a59a5a5a5a5e1fe79e01f9806679e7e1e67e0661e0618667f981fe18600, 0x25a5a5a59a5a5a5a65a59a5a5a5a5a5a65a5a5a59a5a5a5a599801fe606001f87f9f9e6e79f9fe1f8006067f80199e187),
  (0x2a956a95556a956aaa95556a956a956aaa956a95556a956a8787f9e7807e60199e79f8799f819878186199fe607f86180, 0x2a956a95556a956aaa95556a956a956aaa956a95556a956a866007f9818007e1fe7e79d9e7e7f87e001819fe00667861f),
  (0x156a956aaa956a95556aaa956a956a95556a956aaa956a954787f9e7807e60199e79f8799f819878186199fe607f86180, 0x156a956aaa956a95556aaa956a956a95556a956aaa956a95466007f9818007e1fe7e79b9e7e7f87e001819fe00667861f),
  (0x19a659a66659a65999a66659a659a65999a659a66659a65981e1fe79e01f9806679e7e1e67e0661e0618667f981fe1860, 0x19a659a66659a65999a66659a659a65999a659a66659a65999801fe606001f87f9f9e7679f9fe1f8006067f80199e1879),
  (0x2659a65999a659a6665999a659a659a66659a65999a659a641e1fe79e01f9806679e7e1e67e0661e0618667f981fe1860, 0x2659a65999a659a6665999a659a659a66659a65999a659a659801fe606001f87f9f9e6e79f9fe1f8006067f80199e1879),
  (0x16a956a96956a95696a96956a956a95696a956a96956a95680787f9e7807e60199e79f8799f819878186199fe607f8618, 0x16a956a96956a95696a96956a956a95696a956a96956a95686007f9818007e1fe7e79d9e7e7f87e001819fe00667861e7),
  (0x2956a95696a956a9695696a956a956a96956a95696a956a940787f9e7807e60199e79f8799f819878186199fe607f8618, 0x2956a95696a956a9695696a956a956a96956a95696a956a946007f9818007e1fe7e79b9e7e7f87e001819fe00667861e7),
  (0x259a659a5a659a65a59a5a659a659a65a59a659a5a659a65801e1fe79e01f9806679e7e1e67e0661e0618667f981fe186, 0x259a659a5a659a65a59a5a659a659a65a59a659a5a659a659801fe606001f87f9f9e7679f9fe1f8006067f80199e18799),
  (0x1a659a65a59a659a5a65a59a659a659a5a659a65a59a659a401e1fe79e01f9806679e7e1e67e0661e0618667f981fe186, 0x1a659a65a59a659a5a65a59a659a659a5a659a65a59a659a5801fe606001f87f9f9e6e79f9fe1f8006067f80199e18799),
  (0x2aaa955555556aaa9555555555556aaaaaaa955555556aaa980787f9e7807e60199e79f8799f819878186199fe607f860, 0x2aaa955555556aaa9555555555556aaaaaaa955555556aaa8007f9818007e1fe7e79d9e7e7f87e001819fe00667861e67),
  (0x15556aaaaaaa95556aaaaaaaaaaa955555556aaaaaaa9555580787f9e7807e60199e79f8799f819878186199fe607f860, 0x15556aaaaaaa95556aaaaaaaaaaa955555556aaaaaaa95554007f9818007e1fe7e79b9e7e7f87e001819fe00667861e67),
  (0x1999a66666665999a6666666666659999999a666666659998601e1fe79e01f9806679e7e1e67e0661e0618667f981fe18, 0x1999a66666665999a6666666666659999999a66666665999801fe606001f87f9f9e7679f9fe1f8006067f80199e187999),
  (0x266659999999a666599999999999a666666659999999a6664601e1fe79e01f9806679e7e1e67e0661e0618667f981fe18, 0x266659999999a666599999999999a666666659999999a666401fe606001f87f9f9e6e79f9fe1f8006067f80199e187999),
  (0x1696a96969695696a9696969696956969696a969696956968180787f9e7807e60199e79f8799f819878186199fe607f86, 0x1696a96969695696a9696969696956969696a96969695696807f9818007e1fe7e79d9e7e7f87e001819fe00667861e661),
  (0x296956969696a969569696969696a969696956969696a9694180787f9e7807e60199e79f8799f819878186199fe607f86, 0x296956969696a969569696969696a969696956969696a969407f9818007e1fe7e79b9e7e7f87e001819fe00667861e661),
  (0x25a59a5a5a5a65a59a5a5a5a5a5a65a5a5a59a5a5a5a65a598601e1fe79e01f9806679e7e1e67e0661e0618667f981fe0, 0x25a59a5a5a5a65a59a5a5a5a5a5a65a5a5a59a5a5a5a65a581fe606001f87f9f9e7679f9fe1f8006067f80199e1879981),
  (0x1a5a65a5a5a59a5a65a5a5a5a5a59a5a5a5a65a5a5a59a5a58601e1fe79e01f9806679e7e1e67e0661e0618667f981fe0, 0x1a5a65a5a5a59a5a65a5a5a5a5a59a5a5a5a65a5a5a59a5a41fe606001f87f9f9e6e79f9fe1f8006067f80199e1879981),
  (0x156aaa956a95556aaa956a956a95556a956aaa956a95556a86180787f9e7807e60199e79f8799f819878186199fe607f8, 0x156aaa956a95556aaa956a956a95556a956aaa956a95556a87f9818007e1fe7e79d9e7e7f87e001819fe00667861e6601),
  (0x2a95556a956aaa95556a956a956aaa956a95556a956aaa9546180787f9e7807e60199e79f8799f819878186199fe607f8, 0x2a95556a956aaa95556a956a956aaa956a95556a956aaa9547f9818007e1fe7e79b9e7e7f87e001819fe00667861e6601),
  (0x265999a659a6665999a659a659a66659a65999a659a66659818601e1fe79e01f9806679e7e1e67e0661e0618667f981fe, 0x265999a659a6665999a659a659a66659a65999a659a666599fe606001f87f9f9e7679f9fe1f8006067f80199e18799801),
  (0x19a66659a65999a66659a659a65999a659a66659a65999a6418601e1fe79e01f9806679e7e1e67e0661e0618667f981fe, 0x19a66659a65999a66659a659a65999a659a66659a65999a65fe606001f87f9f9e6e79f9fe1f8006067f80199e18799801),
  (0x295696a956a9695696a956a956a96956a95696a956a96956986180787f9e7807e60199e79f8799f819878186199fe607e, 0x295696a956a9695696a956a956a96956a95696a956a969569f9818007e1fe7e79d9e7e7f87e001819fe00667861e66007),
  (0x16a96956a95696a96956a956a95696a956a96956a95696a9586180787f9e7807e60199e79f8799f819878186199fe607e, 0x16a96956a95696a96956a956a95696a956a96956a95696a95f9818007e1fe7e79b9e7e7f87e001819fe00667861e66007),
  (0x1a65a59a659a5a65a59a659a659a5a659a65a59a659a5a659e18601e1fe79e01f9806679e7e1e67e0661e0618667f981e, 0x1a65a59a659a5a65a59a659a659a5a659a65a59a659a5a659e606001f87f9f9e7679f9fe1f8006067f80199e18799801f),
  (0x259a5a659a65a59a5a659a659a65a59a659a5a659a65a59a5e18601e1fe79e01f9806679e7e1e67e0661e0618667f981e, 0x259a5a659a65a59a5a659a659a65a59a659a5a659a65a59a5e606001f87f9f9e6e79f9fe1f8006067f80199e18799801f),
  (0x2aaaaaaa95556aaaaaaaaaaa95555555555555556aaaaaaa9f86180787f9e7807e60199e79f8799f819878186199fe606, 0x2aaaaaaa95556aaaaaaaaaaa95555555555555556aaaaaaa99818007e1fe7e79d9e7e7f87e001819fe00667861e66007f),
  (0x155555556aaa9555555555556aaaaaaaaaaaaaaa955555555f86180787f9e7807e60199e79f8799f819878186199fe606, 0x155555556aaa9555555555556aaaaaaaaaaaaaaa9555555559818007e1fe7e79b9e7e7f87e001819fe00667861e66007f),
  (0x19999999a666599999999999a666666666666666599999999fe18601e1fe79e01f9806679e7e1e67e0661e0618667f980, 0x19999999a666599999999999a666666666666666599999998606001f87f9f9e7679f9fe1f8006067f80199e18799801ff),
  (0x266666665999a666666666665999999999999999a66666665fe18601e1fe79e01f9806679e7e1e67e0661e0618667f980, 0x266666665999a666666666665999999999999999a66666664606001f87f9f9e6e79f9fe1f8006067f80199e18799801ff),
  (0x16969696a969569696969696a9696969696969695696969687f86180787f9e7807e60199e79f8799f819878186199fe60, 0x16969696a969569696969696a969696969696969569696969818007e1fe7e79d9e7e7f87e001819fe00667861e66007f9),
  (0x296969695696a969696969695696969696969696a969696947f86180787f9e7807e60199e79f8799f819878186199fe60, 0x296969695696a969696969695696969696969696a96969695818007e1fe7e79b9e7e7f87e001819fe00667861e66007f9),
  (0x25a5a5a59a5a65a5a5a5a5a59a5a5a5a5a5a5a5a65a5a5a581fe18601e1fe79e01f9806679e7e1e67e0661e0618667f98, 0x25a5a5a59a5a65a5a5a5a5a59a5a5a5a5a5a5a5a65a5a5a5806001f87f9f9e7679f9fe1f8006067f80199e18799801fe7),
  (0x1a5a5a5a65a59a5a5a5a5a5a65a5a5a5a5a5a5a59a5a5a5a41fe18601e1fe79e01f9806679e7e1e67e0661e0618667f98, 0x1a5a5a5a65a59a5a5a5a5a5a65a5a5a5a5a5a5a59a5a5a5a406001f87f9f9e6e79f9fe1f8006067f80199e18799801fe7),
  (0x156a956aaa95556a956a956aaa956a956a956a95556a956a807f86180787f9e7807e60199e79f8799f819878186199fe6, 0x156a956aaa95556a956a956aaa956a956a956a95556a956a818007e1fe7e79d9e7e7f87e001819fe00667861e66007f99),
  (0x2a956a95556aaa956a956a95556a956a956a956aaa956a95407f86180787f9e7807e60199e79f8799f819878186199fe6, 0x2a956a95556aaa956a956a95556a956a956a956aaa956a95418007e1fe7e79b9e7e7f87e001819fe00667861e66007f99),
  (0x2659a65999a66659a659a65999a659a659a659a66659a659981fe18601e1fe79e01f9806679e7e1e67e0661e0618667f8, 0x2659a65999a66659a659a65999a659a659a659a66659a65986001f87f9f9e7679f9fe1f8006067f80199e18799801fe61),
  (0x19a659a6665999a659a659a66659a659a659a65999a659a6581fe18601e1fe79e01f9806679e7e1e67e0661e0618667f8, 0x19a659a6665999a659a659a66659a659a659a65999a659a646001f87f9f9e6e79f9fe1f8006067f80199e18799801fe61),
  (0x2956a95696a96956a956a95696a956a956a956a96956a9568607f86180787f9e7807e60199e79f8799f819878186199fe, 0x2956a95696a96956a956a95696a956a956a956a96956a95698007e1fe7e79d9e7e7f87e001819fe00667861e66007f981),
  (0x16a956a9695696a956a956a96956a956a956a95696a956a94607f86180787f9e7807e60199e79f8799f819878186199fe, 0x16a956a9695696a956a956a96956a956a956a95696a956a958007e1fe7e79b9e7e7f87e001819fe00667861e66007f981),
  (0x1a659a65a59a5a659a659a65a59a659a659a659a5a659a659981fe18601e1fe79e01f9806679e7e1e67e0661e0618667e, 0x1a659a65a59a5a659a659a65a59a659a659a659a5a659a658001f87f9f9e7679f9fe1f8006067f80199e18799801fe607),
  (0x259a659a5a65a59a659a659a5a659a659a659a65a59a659a5981fe18601e1fe79e01f9806679e7e1e67e0661e0618667e, 0x259a659a5a65a59a659a659a5a659a659a659a65a59a659a4001f87f9f9e6e79f9fe1f8006067f80199e18799801fe607),
  (0x15556aaa9555555555556aaaaaaa95556aaa955555556aaa9e607f86180787f9e7807e60199e79f8799f819878186199e, 0x15556aaa9555555555556aaaaaaa95556aaa955555556aaa8007e1fe7e79d9e7e7f87e001819fe00667861e66007f9819),
  (0x2aaa95556aaaaaaaaaaa955555556aaa95556aaaaaaa95555e607f86180787f9e7807e60199e79f8799f819878186199e, 0x2aaa95556aaaaaaaaaaa955555556aaa95556aaaaaaa95554007e1fe7e79b9e7e7f87e001819fe00667861e66007f9819),
  (0x26665999a6666666666659999999a6665999a666666659999f981fe18601e1fe79e01f9806679e7e1e67e0661e0618666, 0x26665999a6666666666659999999a6665999a66666665999801f87f9f9e7679f9fe1f8006067f80199e18799801fe6061),
  (0x1999a666599999999999a66666665999a66659999999a6665f981fe18601e1fe79e01f9806679e7e1e67e0661e0618666, 0x1999a666599999999999a66666665999a66659999999a666401f87f9f9e6e79f9fe1f8006067f80199e18799801fe6061),
  (0x29695696a9696969696956969696a9695696a969696956969fe607f86180787f9e7807e60199e79f8799f819878186198, 0x29695696a9696969696956969696a9695696a96969695696807e1fe7e79d9e7e7f87e001819fe00667861e66007f98181),
  (0x1696a969569696969696a96969695696a96956969696a9695fe607f86180787f9e7807e60199e79f8799f819878186198, 0x1696a969569696969696a96969695696a96956969696a969407e1fe7e79b9e7e7f87e001819fe00667861e66007f98181),
  (0x1a5a65a59a5a5a5a5a5a65a5a5a59a5a65a59a5a5a5a65a587f981fe18601e1fe79e01f9806679e7e1e67e0661e061866, 0x1a5a65a59a5a5a5a5a5a65a5a5a59a5a65a59a5a5a5a65a581f87f9f9e7679f9fe1f8006067f80199e18799801fe60601),
  (0x25a59a5a65a5a5a5a5a59a5a5a5a65a59a5a65a5a5a59a5a47f981fe18601e1fe79e01f9806679e7e1e67e0661e061866, 0x25a59a5a65a5a5a5a5a59a5a5a5a65a59a5a65a5a5a59a5a41f87f9f9e6e79f9fe1f8006067f80199e18799801fe60601),
  (0x2a95556aaa956a956a95556a956aaa95556aaa956a95556a99fe607f86180787f9e7807e60199e79f8799f81987818618, 0x2a95556aaa956a956a95556a956aaa95556aaa956a95556a87e1fe7e79d9e7e7f87e001819fe00667861e66007f981801),
  (0x156aaa95556a956a956aaa956a95556aaa95556a956aaa9559fe607f86180787f9e7807e60199e79f8799f81987818618, 0x156aaa95556a956a956aaa956a95556aaa95556a956aaa9547e1fe7e79b9e7e7f87e001819fe00667861e66007f981801),
  (0x19a6665999a659a659a66659a65999a6665999a659a66659867f981fe18601e1fe79e01f9806679e7e1e67e0661e06186, 0x19a6665999a659a659a66659a65999a6665999a659a666599f87f9f9e7679f9fe1f8006067f80199e18799801fe606001),
  (0x265999a66659a659a65999a659a6665999a66659a65999a6467f981fe18601e1fe79e01f9806679e7e1e67e0661e06186, 0x265999a66659a659a65999a659a6665999a66659a65999a65f87f9f9e6e79f9fe1f8006067f80199e18799801fe606001),
  (0x16a9695696a956a956a96956a95696a9695696a956a96956999fe607f86180787f9e7807e60199e79f8799f8198781860, 0x16a9695696a956a956a96956a95696a9695696a956a969569e1fe7e79d9e7e7f87e001819fe00667861e66007f9818007),
  (0x295696a96956a956a95696a956a9695696a96956a95696a9599fe607f86180787f9e7807e60199e79f8799f8198781860, 0x295696a96956a956a95696a956a9695696a96956a95696a95e1fe7e79b9e7e7f87e001819fe00667861e66007f9818007),
  (0x259a5a65a59a659a659a5a659a65a59a5a65a59a659a5a658667f981fe18601e1fe79e01f9806679e7e1e67e0661e0618, 0x259a5a65a59a659a659a5a659a65a59a5a65a59a659a5a65987f9f9e7679f9fe1f8006067f80199e18799801fe606001f),
  (0x1a65a59a5a659a659a65a59a659a5a65a59a5a659a65a59a4667f981fe18601e1fe79e01f9806679e7e1e67e0661e0618, 0x1a65a59a5a659a659a65a59a659a5a65a59a5a659a65a59a587f9f9e6e79f9fe1f8006067f80199e18799801fe606001f),
  (0x15556aaaaaaaaaaa95555555555555556aaaaaaaaaaaaaaa8199fe607f86180787f9e7807e60199e79f8799f819878186, 0x15556aaaaaaaaaaa95555555555555556aaaaaaaaaaaaaaa81fe7e79d9e7e7f87e001819fe00667861e66007f9818007f),
  (0x2aaa9555555555556aaaaaaaaaaaaaaa95555555555555554199fe607f86180787f9e7807e60199e79f8799f819878186, 0x2aaa9555555555556aaaaaaaaaaaaaaa955555555555555541fe7e79b9e7e7f87e001819fe00667861e66007f9818007f),
  (0x2666599999999999a666666666666666599999999999999998667f981fe18601e1fe79e01f9806679e7e1e67e0661e060, 0x2666599999999999a666666666666666599999999999999987f9f9e7679f9fe1f8006067f80199e18799801fe606001f9),
  (0x1999a666666666665999999999999999a66666666666666658667f981fe18601e1fe79e01f9806679e7e1e67e0661e060, 0x1999a666666666665999999999999999a66666666666666647f9f9e6e79f9fe1f8006067f80199e18799801fe606001f9),
  (0x2969569696969696a969696969696969569696969696969686199fe607f86180787f9e7807e60199e79f8799f81987818, 0x2969569696969696a96969696969696956969696969696969fe7e79d9e7e7f87e001819fe00667861e66007f9818007e1),
  (0x1696a969696969695696969696969696a96969696969696946199fe607f86180787f9e7807e60199e79f8799f81987818, 0x1696a969696969695696969696969696a9696969696969695fe7e79b9e7e7f87e001819fe00667861e66007f9818007e1),
  (0x1a5a65a5a5a5a5a59a5a5a5a5a5a5a5a65a5a5a5a5a5a5a5818667f981fe18601e1fe79e01f9806679e7e1e67e0661e06, 0x1a5a65a5a5a5a5a59a5a5a5a5a5a5a5a65a5a5a5a5a5a5a59f9f9e7679f9fe1f8006067f80199e18799801fe606001f87),
  (0x25a59a5a5a5a5a5a65a5a5a5a5a5a5a59a5a5a5a5a5a5a5a418667f981fe18601e1fe79e01f9806679e7e1e67e0661e06, 0x25a59a5a5a5a5a5a65a5a5a5a5a5a5a59a5a5a5a5a5a5a5a5f9f9e6e79f9fe1f8006067f80199e18799801fe606001f87),
  (0x2a95556a956a956aaa956a956a956a95556a956a956a956a986199fe607f86180787f9e7807e60199e79f8799f8198780, 0x2a95556a956a956aaa956a956a956a95556a956a956a956a9e7e79d9e7e7f87e001819fe00667861e66007f9818007e1f),
  (0x156aaa956a956a95556a956a956a956aaa956a956a956a95586199fe607f86180787f9e7807e60199e79f8799f8198780, 0x156aaa956a956a95556a956a956a956aaa956a956a956a955e7e79b9e7e7f87e001819fe00667861e66007f9818007e1f),
  (0x19a66659a659a65999a659a659a659a66659a659a659a6598618667f981fe18601e1fe79e01f9806679e7e1e67e0661e0, 0x19a66659a659a65999a659a659a659a66659a659a659a65999f9e7679f9fe1f8006067f80199e18799801fe606001f87f),
  (0x265999a659a659a66659a659a659a65999a659a659a659a64618667f981fe18601e1fe79e01f9806679e7e1e67e0661e0, 0x265999a659a659a66659a659a659a65999a659a659a659a659f9e6e79f9fe1f8006067f80199e18799801fe606001f87f),
  (0x16a96956a956a95696a956a956a956a96956a956a956a9568186199fe607f86180787f9e7807e60199e79f8799f819878, 0x16a96956a956a95696a956a956a956a96956a956a956a95687e79d9e7e7f87e001819fe00667861e66007f9818007e1ff),
  (0x295696a956a956a96956a956a956a95696a956a956a956a94186199fe607f86180787f9e7807e60199e79f8799f819878, 0x295696a956a956a96956a956a956a95696a956a956a956a947e79b9e7e7f87e001819fe00667861e66007f9818007e1ff),
  (0x259a5a659a659a65a59a659a659a659a5a659a659a659a6580618667f981fe18601e1fe79e01f9806679e7e1e67e0661e, 0x259a5a659a659a65a59a659a659a659a5a659a659a659a659f9e7679f9fe1f8006067f80199e18799801fe606001f87f9),
  (0x1a65a59a659a659a5a659a659a659a65a59a659a659a659a40618667f981fe18601e1fe79e01f9806679e7e1e67e0661e, 0x1a65a59a659a659a5a659a659a659a65a59a659a659a659a5f9e6e79f9fe1f8006067f80199e18799801fe606001f87f9),
  (0x1555555555556aaaaaaa95556aaa955555556aaa95556aaa98186199fe607f86180787f9e7807e60199e79f8799f81986, 0x1555555555556aaaaaaa95556aaa955555556aaa95556aaa9e79d9e7e7f87e001819fe00667861e66007f9818007e1fe7),
  (0x2aaaaaaaaaaa955555556aaa95556aaaaaaa95556aaa955558186199fe607f86180787f9e7807e60199e79f8799f81986, 0x2aaaaaaaaaaa955555556aaa95556aaaaaaa95556aaa95555e79b9e7e7f87e001819fe00667861e66007f9818007e1fe7),
  (0x26666666666659999999a6665999a66666665999a66659999e0618667f981fe18601e1fe79e01f9806679e7e1e67e0660, 0x26666666666659999999a6665999a66666665999a666599999e7679f9fe1f8006067f80199e18799801fe606001f87f9f),
  (0x199999999999a66666665999a66659999999a6665999a6665e0618667f981fe18601e1fe79e01f9806679e7e1e67e0660, 0x199999999999a66666665999a66659999999a6665999a66659e6e79f9fe1f8006067f80199e18799801fe606001f87f9f),
  (0x29696969696956969696a9695696a96969695696a9695696878186199fe607f86180787f9e7807e60199e79f8799f8198, 0x29696969696956969696a9695696a96969695696a9695696879d9e7e7f87e001819fe00667861e66007f9818007e1fe7f),
  (0x169696969696a96969695696a96956969696a9695696a969478186199fe607f86180787f9e7807e60199e79f8799f8198, 0x169696969696a96969695696a96956969696a9695696a969479b9e7e7f87e001819fe00667861e66007f9818007e1fe7f),
  (0x1a5a5a5a5a5a65a5a5a59a5a65a59a5a5a5a65a59a5a65a581e0618667f981fe18601e1fe79e01f9806679e7e1e67e066, 0x1a5a5a5a5a5a65a5a5a59a5a65a59a5a5a5a65a59a5a65a59e7679f9fe1f8006067f80199e18799801fe606001f87f9f9),
  (0x25a5a5a5a5a59a5a5a5a65a59a5a65a5a5a59a5a65a59a5a41e0618667f981fe18601e1fe79e01f9806679e7e1e67e066, 0x25a5a5a5a5a59a5a5a5a65a59a5a65a5a5a59a5a65a59a5a5e6e79f9fe1f8006067f80199e18799801fe606001f87f9f9),
  (0x2a956a956a95556a956aaa95556aaa956a95556aaa95556a9878186199fe607f86180787f9e7807e60199e79f8799f818, 0x2a956a956a95556a956aaa95556aaa956a95556aaa95556a99d9e7e7f87e001819fe00667861e66007f9818007e1fe7e7),
  (0x156a956a956aaa956a95556aaa95556a956aaa95556aaa955878186199fe607f86180787f9e7807e60199e79f8799f818, 0x156a956a956aaa956a95556aaa95556a956aaa95556aaa9559b9e7e7f87e001819fe00667861e66007f9818007e1fe7e7),
  (0x19a659a659a66659a65999a6665999a659a6665999a66659861e0618667f981fe18601e1fe79e01f9806679e7e1e67e06, 0x19a659a659a66659a65999a6665999a659a6665999a6665987679f9fe1f8006067f80199e18799801fe606001f87f9f9f),
  (0x2659a659a65999a659a6665999a66659a65999a6665999a6461e0618667f981fe18601e1fe79e01f9806679e7e1e67e06, 0x2659a659a65999a659a6665999a66659a65999a6665999a646e79f9fe1f8006067f80199e18799801fe606001f87f9f9f),
  (0x16a956a956a96956a95696a9695696a956a9695696a9695699878186199fe607f86180787f9e7807e60199e79f8799f80, 0x16a956a956a96956a95696a9695696a956a9695696a969569d9e7e7f87e001819fe00667861e66007f9818007e1fe7e79),
  (0x2956a956a95696a956a9695696a96956a95696a9695696a959878186199fe607f86180787f9e7807e60199e79f8799f80, 0x2956a956a95696a956a9695696a96956a95696a9695696a95b9e7e7f87e001819fe00667861e66007f9818007e1fe7e79),
  (0x259a659a659a5a659a65a59a5a65a59a659a5a65a59a5a658661e0618667f981fe18601e1fe79e01f9806679e7e1e67e0, 0x259a659a659a5a659a65a59a5a65a59a659a5a65a59a5a659679f9fe1f8006067f80199e18799801fe606001f87f9f9e7),
  (0x1a659a659a65a59a659a5a65a59a5a659a65a59a5a65a59a4661e0618667f981fe18601e1fe79e01f9806679e7e1e67e0, 0x1a659a659a65a59a659a5a65a59a5a659a65a59a5a65a59a4e79f9fe1f8006067f80199e18799801fe606001f87f9f9e7)
]

def rows2 : List (ℕ × ℕ) := rows0.map mirror
def rows3 : List (ℕ × ℕ) := rows1.map mirror
def rows : List (ℕ × ℕ) := (rows0 ++ rows1) ++ (rows2 ++ rows3)
def S0 : List (ℕ × ℕ) := rows0.map fsp
def S1 : List (ℕ × ℕ) := rows1.map fsp
def S2 : List (ℕ × ℕ) := rows2.map fsp
def S3 : List (ℕ × ℕ) := rows3.map fsp
def S : List (ℕ × ℕ) := (S0 ++ S1) ++ (S2 ++ S3)

theorem rows_len : rows.length = 386 := by decide +kernel

theorem S0_eq : rows0.map (sp 386) = S0 := by decide +kernel

theorem S1_eq : rows1.map (sp 386) = S1 := by decide +kernel

theorem S2_eq : rows2.map (sp 386) = S2 := by decide +kernel

theorem S3_eq : rows3.map (sp 386) = S3 := by decide +kernel

theorem S_eq : rows.map (sp 386) = S := by
  simp only [rows, S, List.map_append, S0_eq, S1_eq, S2_eq, S3_eq]

theorem S_len : S.length = 386 := by rw [← S_eq, List.length_map, rows_len]

def R (p q : ℕ × ℕ) : Bool := good 386 p q

theorem chunk0 : heads R (S.drop 0) 11 = true := by decide +kernel

theorem chunk1 : heads R (S.drop 11) 12 = true := by decide +kernel

theorem chunk2 : heads R (S.drop 23) 12 = true := by decide +kernel

theorem chunk3 : heads R (S.drop 35) 13 = true := by decide +kernel

theorem chunk4 : heads R (S.drop 48) 13 = true := by decide +kernel

theorem chunk5 : heads R (S.drop 61) 14 = true := by decide +kernel

theorem chunk6 : heads R (S.drop 75) 14 = true := by decide +kernel

theorem chunk7 : heads R (S.drop 89) 15 = true := by decide +kernel

theorem chunk8 : heads R (S.drop 104) 16 = true := by decide +kernel

theorem chunk9 : heads R (S.drop 120) 17 = true := by decide +kernel

theorem chunk10 : heads R (S.drop 137) 18 = true := by decide +kernel

theorem chunk11 : heads R (S.drop 155) 20 = true := by decide +kernel

theorem chunk12 : heads R (S.drop 175) 22 = true := by decide +kernel

theorem chunk13 : heads R (S.drop 197) 25 = true := by decide +kernel

theorem chunk14 : heads R (S.drop 222) 30 = true := by decide +kernel

theorem chunk15 : heads R (S.drop 252) 39 = true := by decide +kernel

theorem chunk16 : heads R (S.drop 291) 95 = true := by decide +kernel

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 386 S[i] S[k] = true := by
  have hi' : i < 386 := S_len ▸ hi
  by_cases h0 : i < 11
  · exact heads_spec R S 11 0 chunk0 i k hi hk (by omega) (by omega) hik
  by_cases h1 : i < 23
  · exact heads_spec R S 12 11 chunk1 i k hi hk (by omega) (by omega) hik
  by_cases h2 : i < 35
  · exact heads_spec R S 12 23 chunk2 i k hi hk (by omega) (by omega) hik
  by_cases h3 : i < 48
  · exact heads_spec R S 13 35 chunk3 i k hi hk (by omega) (by omega) hik
  by_cases h4 : i < 61
  · exact heads_spec R S 13 48 chunk4 i k hi hk (by omega) (by omega) hik
  by_cases h5 : i < 75
  · exact heads_spec R S 14 61 chunk5 i k hi hk (by omega) (by omega) hik
  by_cases h6 : i < 89
  · exact heads_spec R S 14 75 chunk6 i k hi hk (by omega) (by omega) hik
  by_cases h7 : i < 104
  · exact heads_spec R S 15 89 chunk7 i k hi hk (by omega) (by omega) hik
  by_cases h8 : i < 120
  · exact heads_spec R S 16 104 chunk8 i k hi hk (by omega) (by omega) hik
  by_cases h9 : i < 137
  · exact heads_spec R S 17 120 chunk9 i k hi hk (by omega) (by omega) hik
  by_cases h10 : i < 155
  · exact heads_spec R S 18 137 chunk10 i k hi hk (by omega) (by omega) hik
  by_cases h11 : i < 175
  · exact heads_spec R S 20 155 chunk11 i k hi hk (by omega) (by omega) hik
  by_cases h12 : i < 197
  · exact heads_spec R S 22 175 chunk12 i k hi hk (by omega) (by omega) hik
  by_cases h13 : i < 222
  · exact heads_spec R S 25 197 chunk13 i k hi hk (by omega) (by omega) hik
  by_cases h14 : i < 252
  · exact heads_spec R S 30 222 chunk14 i k hi hk (by omega) (by omega) hik
  by_cases h15 : i < 291
  · exact heads_spec R S 39 252 chunk15 i k hi hk (by omega) (by omega) hik
  exact heads_spec R S 95 291 chunk16 i k hi hk (by omega) (by omega) hik

/-- `BH(386, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 386) 4 M :=
  of_rows 386 (by norm_num) rows S rows_len S_eq pairs

end Miyamoto386


namespace Cyc418
open ButsonHadamardMatrix ButsonH2Checker

def topRow (i : ℕ) : ℕ × ℕ :=
  (hr 209 0x19986b8d8a314b496280505f8bff47e828051a4b4a3146c758666 208 i ||| (hr 209 0x1f3517d03528defa10be3a18422736417630398da74d926c42578 1 i <<< 209),
   hr 209 0x1b212f5a22b9be1834227babce85cf577910b061f675116bd2136 208 i ||| (hr 209 0x18a34f2aef37afb9ff1743edc98d17a6e00cd34a721d61e35c0ae 208 i <<< 209))

def botRow (i : ℕ) : ℕ × ℕ :=
  (hr 209 0x1d40eb1e1ae1394b2cc01d97a2c64edf0ba3fe77d7b3dd53cb146 208 i ||| (hr 209 0x4ded0a5dd4641e7cbdd8454317a30a886ef4f9e098aee942dec9 208 i <<< 209),
   hr 209 0x1f3517d03528defa10be3a18422736417630398da74d926c42578 1 i ||| (hr 209 0x667947275ceb4b69d7fafa07400b817d7fae5b4b5ceb938a7999 208 i <<< 209))

def rows0 : List (ℕ × ℕ) := (List.range 105).map topRow
def rows1 : List (ℕ × ℕ) := (List.range 104).map (fun i => topRow (i + 105))
def rows2 : List (ℕ × ℕ) := (List.range 105).map botRow
def rows3 : List (ℕ × ℕ) := (List.range 104).map (fun i => botRow (i + 105))
def rows : List (ℕ × ℕ) := (rows0 ++ rows1) ++ (rows2 ++ rows3)
def S0 : List (ℕ × ℕ) := rows0.map fsp
def S1 : List (ℕ × ℕ) := rows1.map fsp
def S2 : List (ℕ × ℕ) := rows2.map fsp
def S3 : List (ℕ × ℕ) := rows3.map fsp
def S : List (ℕ × ℕ) := (S0 ++ S1) ++ (S2 ++ S3)

theorem rows_len : rows.length = 418 := by decide +kernel

theorem S0_eq : rows0.map (sp 418) = S0 := by decide +kernel

theorem S1_eq : rows1.map (sp 418) = S1 := by decide +kernel

theorem S2_eq : rows2.map (sp 418) = S2 := by decide +kernel

theorem S3_eq : rows3.map (sp 418) = S3 := by decide +kernel

theorem S_eq : rows.map (sp 418) = S := by
  simp only [rows, S, List.map_append, S0_eq, S1_eq, S2_eq, S3_eq]

theorem S_len : S.length = 418 := by rw [← S_eq, List.length_map, rows_len]

def R (p q : ℕ × ℕ) : Bool := good 418 p q

theorem chunk0 : heads R (S.drop 0) 10 = true := by decide +kernel

theorem chunk1 : heads R (S.drop 10) 11 = true := by decide +kernel

theorem chunk2 : heads R (S.drop 21) 11 = true := by decide +kernel

theorem chunk3 : heads R (S.drop 32) 11 = true := by decide +kernel

theorem chunk4 : heads R (S.drop 43) 12 = true := by decide +kernel

theorem chunk5 : heads R (S.drop 55) 12 = true := by decide +kernel

theorem chunk6 : heads R (S.drop 67) 13 = true := by decide +kernel

theorem chunk7 : heads R (S.drop 80) 13 = true := by decide +kernel

theorem chunk8 : heads R (S.drop 93) 14 = true := by decide +kernel

theorem chunk9 : heads R (S.drop 107) 14 = true := by decide +kernel

theorem chunk10 : heads R (S.drop 121) 15 = true := by decide +kernel

theorem chunk11 : heads R (S.drop 136) 16 = true := by decide +kernel

theorem chunk12 : heads R (S.drop 152) 17 = true := by decide +kernel

theorem chunk13 : heads R (S.drop 169) 18 = true := by decide +kernel

theorem chunk14 : heads R (S.drop 187) 20 = true := by decide +kernel

theorem chunk15 : heads R (S.drop 207) 22 = true := by decide +kernel

theorem chunk16 : heads R (S.drop 229) 25 = true := by decide +kernel

theorem chunk17 : heads R (S.drop 254) 30 = true := by decide +kernel

theorem chunk18 : heads R (S.drop 284) 39 = true := by decide +kernel

theorem chunk19 : heads R (S.drop 323) 95 = true := by decide +kernel

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 418 S[i] S[k] = true := by
  have hi' : i < 418 := S_len ▸ hi
  by_cases h0 : i < 10
  · exact heads_spec R S 10 0 chunk0 i k hi hk (by omega) (by omega) hik
  by_cases h1 : i < 21
  · exact heads_spec R S 11 10 chunk1 i k hi hk (by omega) (by omega) hik
  by_cases h2 : i < 32
  · exact heads_spec R S 11 21 chunk2 i k hi hk (by omega) (by omega) hik
  by_cases h3 : i < 43
  · exact heads_spec R S 11 32 chunk3 i k hi hk (by omega) (by omega) hik
  by_cases h4 : i < 55
  · exact heads_spec R S 12 43 chunk4 i k hi hk (by omega) (by omega) hik
  by_cases h5 : i < 67
  · exact heads_spec R S 12 55 chunk5 i k hi hk (by omega) (by omega) hik
  by_cases h6 : i < 80
  · exact heads_spec R S 13 67 chunk6 i k hi hk (by omega) (by omega) hik
  by_cases h7 : i < 93
  · exact heads_spec R S 13 80 chunk7 i k hi hk (by omega) (by omega) hik
  by_cases h8 : i < 107
  · exact heads_spec R S 14 93 chunk8 i k hi hk (by omega) (by omega) hik
  by_cases h9 : i < 121
  · exact heads_spec R S 14 107 chunk9 i k hi hk (by omega) (by omega) hik
  by_cases h10 : i < 136
  · exact heads_spec R S 15 121 chunk10 i k hi hk (by omega) (by omega) hik
  by_cases h11 : i < 152
  · exact heads_spec R S 16 136 chunk11 i k hi hk (by omega) (by omega) hik
  by_cases h12 : i < 169
  · exact heads_spec R S 17 152 chunk12 i k hi hk (by omega) (by omega) hik
  by_cases h13 : i < 187
  · exact heads_spec R S 18 169 chunk13 i k hi hk (by omega) (by omega) hik
  by_cases h14 : i < 207
  · exact heads_spec R S 20 187 chunk14 i k hi hk (by omega) (by omega) hik
  by_cases h15 : i < 229
  · exact heads_spec R S 22 207 chunk15 i k hi hk (by omega) (by omega) hik
  by_cases h16 : i < 254
  · exact heads_spec R S 25 229 chunk16 i k hi hk (by omega) (by omega) hik
  by_cases h17 : i < 284
  · exact heads_spec R S 30 254 chunk17 i k hi hk (by omega) (by omega) hik
  by_cases h18 : i < 323
  · exact heads_spec R S 39 284 chunk18 i k hi hk (by omega) (by omega) hik
  exact heads_spec R S 95 323 chunk19 i k hi hk (by omega) (by omega) hik

/-- `BH(418, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 418) 4 M :=
  of_rows 418 (by norm_num) rows S rows_len S_eq pairs

end Cyc418


namespace Cyc426
open ButsonHadamardMatrix ButsonH2Checker

def topRow (i : ℕ) : ℕ × ℕ :=
  (hr 213 0xa468e14e86fb704faba480297333a50049757c83b7d85ca1c5894 212 i ||| (hr 213 0x1654169dad7afc503a3fc719a9ab18c709f891a2939a15258024e 1 i <<< 213),
   hr 213 0xcdc37907ca0ca3a27dda909b1806364256ef91714c14f827b0ecc 212 i ||| (hr 213 0x1b2141219bc73dc500eb74f5da5f309174998a6ab97a81d4d062c0 212 i <<< 213))

def botRow (i : ℕ) : ℕ × ℕ :=
  (hr 213 0xd182cae057a75594664ba2433e96ebcbb5c028ef38f66120a136 212 i ||| (hr 213 0x1323c86f835f35c5d82256f64e7f9c9bda9106e8eb3eb07d84f133 212 i <<< 213),
   hr 213 0x1654169dad7afc503a3fc719a9ab18c709f891a2939a15258024e 1 i ||| (hr 213 0x15b971eb179048fb0545b7fd68ccc5affb68a837c4827a35e3a76b 212 i <<< 213))

def rows0 : List (ℕ × ℕ) := (List.range 107).map topRow
def rows1 : List (ℕ × ℕ) := (List.range 106).map (fun i => topRow (i + 107))
def rows2 : List (ℕ × ℕ) := (List.range 107).map botRow
def rows3 : List (ℕ × ℕ) := (List.range 106).map (fun i => botRow (i + 107))
def rows : List (ℕ × ℕ) := (rows0 ++ rows1) ++ (rows2 ++ rows3)
def S0 : List (ℕ × ℕ) := rows0.map fsp
def S1 : List (ℕ × ℕ) := rows1.map fsp
def S2 : List (ℕ × ℕ) := rows2.map fsp
def S3 : List (ℕ × ℕ) := rows3.map fsp
def S : List (ℕ × ℕ) := (S0 ++ S1) ++ (S2 ++ S3)

theorem rows_len : rows.length = 426 := by decide +kernel

theorem S0_eq : rows0.map (sp 426) = S0 := by decide +kernel

theorem S1_eq : rows1.map (sp 426) = S1 := by decide +kernel

theorem S2_eq : rows2.map (sp 426) = S2 := by decide +kernel

theorem S3_eq : rows3.map (sp 426) = S3 := by decide +kernel

theorem S_eq : rows.map (sp 426) = S := by
  simp only [rows, S, List.map_append, S0_eq, S1_eq, S2_eq, S3_eq]

theorem S_len : S.length = 426 := by rw [← S_eq, List.length_map, rows_len]

def R (p q : ℕ × ℕ) : Bool := good 426 p q

theorem chunk0 : heads R (S.drop 0) 10 = true := by decide +kernel

theorem chunk1 : heads R (S.drop 10) 10 = true := by decide +kernel

theorem chunk2 : heads R (S.drop 20) 11 = true := by decide +kernel

theorem chunk3 : heads R (S.drop 31) 11 = true := by decide +kernel

theorem chunk4 : heads R (S.drop 42) 11 = true := by decide +kernel

theorem chunk5 : heads R (S.drop 53) 12 = true := by decide +kernel

theorem chunk6 : heads R (S.drop 65) 12 = true := by decide +kernel

theorem chunk7 : heads R (S.drop 77) 13 = true := by decide +kernel

theorem chunk8 : heads R (S.drop 90) 13 = true := by decide +kernel

theorem chunk9 : heads R (S.drop 103) 14 = true := by decide +kernel

theorem chunk10 : heads R (S.drop 117) 14 = true := by decide +kernel

theorem chunk11 : heads R (S.drop 131) 15 = true := by decide +kernel

theorem chunk12 : heads R (S.drop 146) 16 = true := by decide +kernel

theorem chunk13 : heads R (S.drop 162) 17 = true := by decide +kernel

theorem chunk14 : heads R (S.drop 179) 18 = true := by decide +kernel

theorem chunk15 : heads R (S.drop 197) 20 = true := by decide +kernel

theorem chunk16 : heads R (S.drop 217) 22 = true := by decide +kernel

theorem chunk17 : heads R (S.drop 239) 25 = true := by decide +kernel

theorem chunk18 : heads R (S.drop 264) 30 = true := by decide +kernel

theorem chunk19 : heads R (S.drop 294) 40 = true := by decide +kernel

theorem chunk20 : heads R (S.drop 334) 92 = true := by decide +kernel

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 426 S[i] S[k] = true := by
  have hi' : i < 426 := S_len ▸ hi
  by_cases h0 : i < 10
  · exact heads_spec R S 10 0 chunk0 i k hi hk (by omega) (by omega) hik
  by_cases h1 : i < 20
  · exact heads_spec R S 10 10 chunk1 i k hi hk (by omega) (by omega) hik
  by_cases h2 : i < 31
  · exact heads_spec R S 11 20 chunk2 i k hi hk (by omega) (by omega) hik
  by_cases h3 : i < 42
  · exact heads_spec R S 11 31 chunk3 i k hi hk (by omega) (by omega) hik
  by_cases h4 : i < 53
  · exact heads_spec R S 11 42 chunk4 i k hi hk (by omega) (by omega) hik
  by_cases h5 : i < 65
  · exact heads_spec R S 12 53 chunk5 i k hi hk (by omega) (by omega) hik
  by_cases h6 : i < 77
  · exact heads_spec R S 12 65 chunk6 i k hi hk (by omega) (by omega) hik
  by_cases h7 : i < 90
  · exact heads_spec R S 13 77 chunk7 i k hi hk (by omega) (by omega) hik
  by_cases h8 : i < 103
  · exact heads_spec R S 13 90 chunk8 i k hi hk (by omega) (by omega) hik
  by_cases h9 : i < 117
  · exact heads_spec R S 14 103 chunk9 i k hi hk (by omega) (by omega) hik
  by_cases h10 : i < 131
  · exact heads_spec R S 14 117 chunk10 i k hi hk (by omega) (by omega) hik
  by_cases h11 : i < 146
  · exact heads_spec R S 15 131 chunk11 i k hi hk (by omega) (by omega) hik
  by_cases h12 : i < 162
  · exact heads_spec R S 16 146 chunk12 i k hi hk (by omega) (by omega) hik
  by_cases h13 : i < 179
  · exact heads_spec R S 17 162 chunk13 i k hi hk (by omega) (by omega) hik
  by_cases h14 : i < 197
  · exact heads_spec R S 18 179 chunk14 i k hi hk (by omega) (by omega) hik
  by_cases h15 : i < 217
  · exact heads_spec R S 20 197 chunk15 i k hi hk (by omega) (by omega) hik
  by_cases h16 : i < 239
  · exact heads_spec R S 22 217 chunk16 i k hi hk (by omega) (by omega) hik
  by_cases h17 : i < 264
  · exact heads_spec R S 25 239 chunk17 i k hi hk (by omega) (by omega) hik
  by_cases h18 : i < 294
  · exact heads_spec R S 30 264 chunk18 i k hi hk (by omega) (by omega) hik
  by_cases h19 : i < 334
  · exact heads_spec R S 40 294 chunk19 i k hi hk (by omega) (by omega) hik
  exact heads_spec R S 92 334 chunk20 i k hi hk (by omega) (by omega) hik

/-- `BH(426, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 426) 4 M :=
  of_rows 426 (by norm_num) rows S rows_len S_eq pairs

end Cyc426


namespace QH438
open ButsonHadamardMatrix ButsonH2Checker

def blkRow (bdA a0 a1 a2 a3 uA2 bdB b0 b1 b2 b3 uB0 : ℕ) : List (ℕ × ℕ) :=
  (List.range 109).map (fun i =>
    ((((bdA ||| (hr 109 a0 108 i <<< 2)) ||| (hr 109 a1 108 i <<< 111)) |||
      (hr 109 a2 uA2 i <<< 220)) ||| (hr 109 a3 uA2 i <<< 329),
     (((bdB ||| (hr 109 b0 uB0 i <<< 2)) ||| (hr 109 b1 uB0 i <<< 111)) |||
      (hr 109 b2 108 i <<< 220)) ||| (hr 109 b3 108 i <<< 329)))

def border : List (ℕ × ℕ) := [
  (0x1, 0x3),
  (0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000002, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000003)
]

def rows0 : List (ℕ × ℕ) :=
  border ++
  blkRow 0 0x8ad9c60b17a4ffc97a3418e6d44 0x1752639f4e85b003685cbe7192ba 0x2274941bbeac1bcb3540424a0fa 0x11f9c3f334a11ffbd39d87847c59 1
    0 0x1752639f4e85b003685cbe7192ba 0x1752639f4e85b003685cbe7192bb 0x6116dbc8d3ad178b953a0866546 0xa9a9ef22e9677819146993fe5b5 108

def rows1 : List (ℕ × ℕ) :=
  blkRow 0 0x1752639f4e85b003685cbe7192ba 0x8ad9c60b17a4ffc97a3418e6d44 0x11f9c3f334a11ffbd39d87847c59 0x2274941bbeac1bcb3540424a0fa 1
    0 0x1752639f4e85b003685cbe7192bb 0x1752639f4e85b003685cbe7192ba 0xa9a9ef22e9677819146993fe5b5 0x6116dbc8d3ad178b953a0866546 108

def rows2 : List (ℕ × ℕ) :=
  blkRow 2 0x75667be8d58b85d28d3b0925de7 0x149600d9a75d9f8465a2ec21a9aa 0x1752639f4e85b003685cbe7192ba 0x1752639f4e85b003685cbe7192bb 108
    2 0x1dd8b6be44153e434cabfbdb5f05 0xe063c0ccb5ee0042c62787b83a6 0x8ad9c60b17a4ffc97a3418e6d44 0x1752639f4e85b003685cbe7192ba 1

def rows3 : List (ℕ × ℕ) :=
  blkRow 2 0x149600d9a75d9f8465a2ec21a9aa 0x75667be8d58b85d28d3b0925de7 0x1752639f4e85b003685cbe7192bb 0x1752639f4e85b003685cbe7192ba 108
    2 0xe063c0ccb5ee0042c62787b83a6 0x1dd8b6be44153e434cabfbdb5f05 0x1752639f4e85b003685cbe7192ba 0x8ad9c60b17a4ffc97a3418e6d44 1

def rows : List (ℕ × ℕ) := (rows0 ++ rows1) ++ (rows2 ++ rows3)
def S0 : List (ℕ × ℕ) := rows0.map fsp
def S1 : List (ℕ × ℕ) := rows1.map fsp
def S2 : List (ℕ × ℕ) := rows2.map fsp
def S3 : List (ℕ × ℕ) := rows3.map fsp
def S : List (ℕ × ℕ) := (S0 ++ S1) ++ (S2 ++ S3)

theorem rows_len : rows.length = 438 := by decide +kernel

theorem S0_eq : rows0.map (sp 438) = S0 := by decide +kernel

theorem S1_eq : rows1.map (sp 438) = S1 := by decide +kernel

theorem S2_eq : rows2.map (sp 438) = S2 := by decide +kernel

theorem S3_eq : rows3.map (sp 438) = S3 := by decide +kernel

theorem S_eq : rows.map (sp 438) = S := by
  simp only [rows, S, List.map_append, S0_eq, S1_eq, S2_eq, S3_eq]

theorem S_len : S.length = 438 := by rw [← S_eq, List.length_map, rows_len]

def R (p q : ℕ × ℕ) : Bool := good 438 p q

theorem chunk0 : heads R (S.drop 0) 10 = true := by decide +kernel

theorem chunk1 : heads R (S.drop 10) 10 = true := by decide +kernel

theorem chunk2 : heads R (S.drop 20) 10 = true := by decide +kernel

theorem chunk3 : heads R (S.drop 30) 11 = true := by decide +kernel

theorem chunk4 : heads R (S.drop 41) 11 = true := by decide +kernel

theorem chunk5 : heads R (S.drop 52) 11 = true := by decide +kernel

theorem chunk6 : heads R (S.drop 63) 12 = true := by decide +kernel

theorem chunk7 : heads R (S.drop 75) 12 = true := by decide +kernel

theorem chunk8 : heads R (S.drop 87) 13 = true := by decide +kernel

theorem chunk9 : heads R (S.drop 100) 13 = true := by decide +kernel

theorem chunk10 : heads R (S.drop 113) 14 = true := by decide +kernel

theorem chunk11 : heads R (S.drop 127) 14 = true := by decide +kernel

theorem chunk12 : heads R (S.drop 141) 15 = true := by decide +kernel

theorem chunk13 : heads R (S.drop 156) 16 = true := by decide +kernel

theorem chunk14 : heads R (S.drop 172) 17 = true := by decide +kernel

theorem chunk15 : heads R (S.drop 189) 18 = true := by decide +kernel

theorem chunk16 : heads R (S.drop 207) 20 = true := by decide +kernel

theorem chunk17 : heads R (S.drop 227) 22 = true := by decide +kernel

theorem chunk18 : heads R (S.drop 249) 25 = true := by decide +kernel

theorem chunk19 : heads R (S.drop 274) 30 = true := by decide +kernel

theorem chunk20 : heads R (S.drop 304) 39 = true := by decide +kernel

theorem chunk21 : heads R (S.drop 343) 95 = true := by decide +kernel

theorem pairs (i k : ℕ) (hi : i < S.length) (hk : k < S.length) (hik : i < k) :
    good 438 S[i] S[k] = true := by
  have hi' : i < 438 := S_len ▸ hi
  by_cases h0 : i < 10
  · exact heads_spec R S 10 0 chunk0 i k hi hk (by omega) (by omega) hik
  by_cases h1 : i < 20
  · exact heads_spec R S 10 10 chunk1 i k hi hk (by omega) (by omega) hik
  by_cases h2 : i < 30
  · exact heads_spec R S 10 20 chunk2 i k hi hk (by omega) (by omega) hik
  by_cases h3 : i < 41
  · exact heads_spec R S 11 30 chunk3 i k hi hk (by omega) (by omega) hik
  by_cases h4 : i < 52
  · exact heads_spec R S 11 41 chunk4 i k hi hk (by omega) (by omega) hik
  by_cases h5 : i < 63
  · exact heads_spec R S 11 52 chunk5 i k hi hk (by omega) (by omega) hik
  by_cases h6 : i < 75
  · exact heads_spec R S 12 63 chunk6 i k hi hk (by omega) (by omega) hik
  by_cases h7 : i < 87
  · exact heads_spec R S 12 75 chunk7 i k hi hk (by omega) (by omega) hik
  by_cases h8 : i < 100
  · exact heads_spec R S 13 87 chunk8 i k hi hk (by omega) (by omega) hik
  by_cases h9 : i < 113
  · exact heads_spec R S 13 100 chunk9 i k hi hk (by omega) (by omega) hik
  by_cases h10 : i < 127
  · exact heads_spec R S 14 113 chunk10 i k hi hk (by omega) (by omega) hik
  by_cases h11 : i < 141
  · exact heads_spec R S 14 127 chunk11 i k hi hk (by omega) (by omega) hik
  by_cases h12 : i < 156
  · exact heads_spec R S 15 141 chunk12 i k hi hk (by omega) (by omega) hik
  by_cases h13 : i < 172
  · exact heads_spec R S 16 156 chunk13 i k hi hk (by omega) (by omega) hik
  by_cases h14 : i < 189
  · exact heads_spec R S 17 172 chunk14 i k hi hk (by omega) (by omega) hik
  by_cases h15 : i < 207
  · exact heads_spec R S 18 189 chunk15 i k hi hk (by omega) (by omega) hik
  by_cases h16 : i < 227
  · exact heads_spec R S 20 207 chunk16 i k hi hk (by omega) (by omega) hik
  by_cases h17 : i < 249
  · exact heads_spec R S 22 227 chunk17 i k hi hk (by omega) (by omega) hik
  by_cases h18 : i < 274
  · exact heads_spec R S 25 249 chunk18 i k hi hk (by omega) (by omega) hik
  by_cases h19 : i < 304
  · exact heads_spec R S 30 274 chunk19 i k hi hk (by omega) (by omega) hik
  by_cases h20 : i < 343
  · exact heads_spec R S 39 304 chunk20 i k hi hk (by omega) (by omega) hik
  exact heads_spec R S 95 343 chunk21 i k hi hk (by omega) (by omega) hik

/-- `BH(438, 4)`. -/
theorem bh : ∃ M, IsButsonHadamard (n := 438) 4 M :=
  of_rows 438 (by norm_num) rows S rows_len S_eq pairs

end QH438

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1.H2 := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact TBorder358.bh
  · exact Cyc366.bh
  · exact Blk378.bh
  · exact Cyc382.bh
  · exact Miyamoto386.bh
  · exact Cyc418.bh
  · exact Cyc426.bh
  · exact QH438.bh
