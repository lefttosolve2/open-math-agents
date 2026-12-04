import OMAReductions.R_oeis_a263206_R1

/-!
The finite prefix of A263206. Each certificate row gives one witness for all new inputs
through its bound. Consecutive rows share the prime count at their common boundary.

The bitmask sieve and population-count lemmas come from the merged main file
proofs/oeis-a262999.lean (open-math-agents, Apache-2.0). Their original notice follows.
Attribution. The sieve (`multMask`, `stepW`, `sieveW`, ...), the SWAR population count
(`dsum`, `swar`, `pc`, ...) and the certified-table checker (`Good`, `chk`, ...) are adapted
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

-/

namespace A263206Certificate

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    linear_combination (q : ℤ) * hs
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x)))))))))))))) % 2 ^ 32768

theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8
      (swar 1024 16 (swar 512 32 (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512
        (swar 16 1024 (swar 8 2048 (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 16384) (w2 := 32768) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The prime bitmask of `[0, 3001)`, sieved by `2, ..., 54`. -/
def smallSieve : ℕ := sieveW 0 3001 (List.range' 2 53)

theorem testBit_smallSieve {i : ℕ} (hi : i < 3001) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 53, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 3001 → p ∈ List.range' 2 53 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 53, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 3001) _ hall h2, zero_add]


-- The primes below 3001.
set_option maxRecDepth 2000 in
def ds : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
  2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
  2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
  2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
  2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999]

set_option maxRecDepth 10000 in
theorem ds_eq : ds = (List.range 3001).filter (fun p => smallSieve.testBit p) := by decide +kernel

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 3001 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `3001 ^ 2`. -/
def NMax : ℕ := 3001 * 3001

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]

/-- An endpoint records the last covered input, its prime witness, and the rank of that prime. -/
structure Point where
  bound : ℕ
  q : ℕ
  rank : ℕ
  deriving DecidableEq

def Covered (p : Point) : Prop :=
  Nat.primeCounting p.q = p.rank ∧
    ∀ n, 0 < n → n ≤ p.bound →
      ∃ q : ℕ, n ^ 2 < q ∧ q < (n + 2) ^ 2 ∧ q.Prime ∧ (Nat.primeCounting q).Prime

/-- The segment begins just after the previous witness and includes the next witness. -/
def checkStep (lo width bits rankLo rankWidth rankBits : ℕ) (a b : Point) : Bool :=
  decide (lo ≤ a.q + 1 ∧ a.q < b.q ∧ b.q < lo + width ∧ b.q - a.q ≤ 32768 ∧
    b.bound ^ 2 < b.q ∧ b.q < (a.bound + 3) ^ 2 ∧
    bits.testBit (b.q - lo) = true ∧
    rankLo ≤ b.rank ∧ b.rank < rankLo + rankWidth ∧ rankBits.testBit (b.rank - rankLo) = true ∧
    b.rank = a.rank + segCount bits (a.q + 1 - lo) (b.q - a.q))

theorem checkStep_sound {lo width bits rankLo rankWidth rankBits : ℕ}
    (hb : ∀ i < width, bits.testBit i = true ↔ (lo + i).Prime)
    (hr : ∀ i < rankWidth, rankBits.testBit i = true ↔ (rankLo + i).Prime)
    {a b : Point} (h : checkStep lo width bits rankLo rankWidth rankBits a b = true)
    (ha : Covered a) : Covered b := by
  obtain ⟨hl, hab, hu, hg, hsq, hsq', hbit, hrl, hru, hrbit, hk⟩ := of_decide_eq_true h
  have hqlo : lo ≤ b.q := by omega
  have hp := (hb (b.q - lo) (by omega)).mp hbit
  have hpr := (hr (b.rank - rankLo) (by omega)).mp hrbit
  rw [Nat.add_sub_of_le hqlo] at hp
  rw [Nat.add_sub_of_le hrl] at hpr
  obtain ⟨hcount, hold⟩ := ha
  have hc : Nat.primeCounting b.q = b.rank := by
    change Nat.count Nat.Prime (b.q + 1) = _
    change Nat.count Nat.Prime (a.q + 1) = _ at hcount
    rw [show b.q + 1 = (a.q + 1) + (b.q - a.q) by omega, Nat.count_add, hcount, hk,
      segCount_eq _ _ hg]
    congr 1
    apply count_congr_lt
    intro i hi
    rw [hb _ (by omega), show lo + (a.q + 1 - lo + i) = a.q + 1 + i by omega]
  refine ⟨hc, ?_⟩
  intro n hn hn'
  by_cases hprev : n ≤ a.bound
  · exact hold n hn hprev
  · refine ⟨b.q, (Nat.pow_le_pow_left hn' 2).trans_lt hsq, ?_, hp, hc ▸ hpr⟩
    exact hsq'.trans_le (Nat.pow_le_pow_left (by omega) 2)

def chain (step : Point → Point → Bool) (last : Point) : Point → List Point → Bool
  | a, [] => decide (a = last)
  | a, b :: rest => step a b && chain step last b rest

theorem chain_sound {step : Point → Point → Bool} {last : Point}
    (hs : ∀ a b, step a b = true → Covered a → Covered b) (rows : List Point) :
    ∀ a, chain step last a rows = true → Covered a → Covered last := by
  induction rows with
  | nil => intro a h ha
           exact (show a = last from of_decide_eq_true h) ▸ ha
  | cons b rest ih =>
    intro a h ha
    simp only [chain, Bool.and_eq_true] at h
    obtain ⟨hab, hrest⟩ := h
    exact ih b hrest (hs a b hab ha)

def window (a b : Point) (rows : List Point) : Bool :=
  let lo := a.q + 1
  let width := b.q - a.q
  let rankWidth := b.rank + 1 - a.rank
  chain (checkStep lo width (sieveW lo width ds) a.rank rankWidth
    (sieveW a.rank rankWidth ds)) b a rows

theorem window_sound (a b : Point) (rows : List Point)
    (hw : a.q + 1 + (b.q - a.q) ≤ NMax)
    (hr : a.rank + (b.rank + 1 - a.rank) ≤ NMax)
    (h : window a b rows = true) : Covered a → Covered b :=
  chain_sound (fun _ _ => checkStep_sound (testBit_sieveW_ds hw) (testBit_sieveW_ds hr)) rows a h

theorem base : Covered ⟨0, 0, 0⟩ := ⟨Nat.primeCounting_zero, by intro n hn hb; exact (hn.not_ge hb).elim⟩

def rows0 : List Point := [
  ⟨2, 5, 3⟩, ⟨4, 17, 7⟩, ⟨6, 41, 13⟩,
  ⟨8, 67, 19⟩, ⟨10, 109, 29⟩, ⟨12, 157, 37⟩,
  ⟨14, 211, 47⟩, ⟨16, 277, 59⟩, ⟨18, 331, 67⟩,
  ⟨20, 401, 79⟩, ⟨22, 509, 97⟩, ⟨24, 587, 107⟩,
  ⟨26, 709, 127⟩, ⟨28, 797, 139⟩, ⟨30, 919, 157⟩,
  ⟨32, 1031, 173⟩, ⟨34, 1171, 193⟩, ⟨36, 1297, 211⟩,
  ⟨38, 1447, 229⟩, ⟨40, 1621, 257⟩, ⟨42, 1787, 277⟩,
  ⟨43, 1913, 293⟩, ⟨45, 2027, 307⟩, ⟨47, 2221, 331⟩,
  ⟨49, 2417, 359⟩, ⟨51, 2609, 379⟩, ⟨53, 2897, 419⟩,
  ⟨55, 3067, 439⟩, ⟨57, 3259, 461⟩, ⟨59, 3517, 491⟩,
  ⟨61, 3733, 521⟩, ⟨63, 4027, 557⟩, ⟨65, 4273, 587⟩,
  ⟨67, 4517, 613⟩, ⟨69, 4787, 643⟩, ⟨71, 5059, 677⟩,
  ⟨73, 5381, 709⟩, ⟨75, 5651, 743⟩, ⟨77, 6037, 787⟩,
  ⟨79, 6311, 821⟩, ⟨81, 6599, 853⟩, ⟨83, 6899, 887⟩,
  ⟨85, 7283, 929⟩, ⟨87, 7607, 967⟩, ⟨89, 8011, 1009⟩,
  ⟨91, 8287, 1039⟩, ⟨93, 8719, 1087⟩, ⟨95, 9041, 1123⟩,
  ⟨97, 9461, 1171⟩, ⟨99, 9833, 1213⟩, ⟨101, 10267, 1259⟩,
  ⟨103, 10631, 1297⟩, ⟨104, 10853, 1319⟩, ⟨106, 11257, 1361⟩,
  ⟨108, 11743, 1409⟩, ⟨110, 12113, 1451⟩, ⟨112, 12547, 1499⟩,
  ⟨114, 13003, 1549⟩, ⟨116, 13469, 1597⟩, ⟨118, 14051, 1657⟩,
  ⟨120, 14437, 1693⟩, ⟨122, 14923, 1747⟩, ⟨124, 15413, 1801⟩,
  ⟨126, 15973, 1861⟩]

def rows1 : List Point := [
  ⟨128, 16411, 1901⟩, ⟨130, 16901, 1949⟩, ⟨132, 17483, 2011⟩,
  ⟨134, 17987, 2063⟩, ⟨136, 18617, 2129⟩, ⟨138, 19213, 2179⟩,
  ⟨140, 19759, 2237⟩, ⟨142, 20231, 2287⟩, ⟨144, 20759, 2339⟩,
  ⟨146, 21317, 2393⟩, ⟨148, 21937, 2459⟩, ⟨150, 22549, 2521⟩,
  ⟨152, 23209, 2591⟩, ⟨154, 23801, 2647⟩, ⟨156, 24379, 2707⟩,
  ⟨158, 25057, 2767⟩, ⟨160, 25601, 2819⟩, ⟨162, 26263, 2887⟩,
  ⟨164, 26921, 2953⟩, ⟨166, 27581, 3011⟩, ⟨168, 28279, 3079⟩,
  ⟨170, 29101, 3163⟩, ⟨172, 29641, 3217⟩, ⟨174, 30557, 3299⟩,
  ⟨176, 31033, 3343⟩, ⟨178, 31729, 3413⟩, ⟨180, 32533, 3491⟩,
  ⟨182, 33191, 3557⟩, ⟨184, 33911, 3631⟩, ⟨186, 34607, 3697⟩,
  ⟨188, 35363, 3767⟩, ⟨190, 36251, 3847⟩, ⟨192, 36887, 3911⟩,
  ⟨194, 37657, 3989⟩, ⟨196, 38459, 4057⟩, ⟨198, 39217, 4129⟩,
  ⟨200, 40093, 4211⟩, ⟨202, 40819, 4273⟩, ⟨204, 41647, 4357⟩,
  ⟨206, 42461, 4441⟩, ⟨208, 43283, 4517⟩, ⟨210, 44111, 4591⟩,
  ⟨212, 44971, 4673⟩, ⟨214, 45863, 4751⟩, ⟨216, 46751, 4831⟩,
  ⟨218, 47563, 4903⟩, ⟨220, 48481, 4987⟩, ⟨222, 49411, 5077⟩,
  ⟨224, 50177, 5153⟩, ⟨226, 51131, 5231⟩, ⟨228, 52051, 5323⟩,
  ⟨230, 52903, 5399⟩, ⟨232, 54001, 5501⟩, ⟨234, 54779, 5573⟩,
  ⟨236, 55697, 5653⟩, ⟨238, 56701, 5749⟩, ⟨240, 57649, 5839⟩,
  ⟨242, 58567, 5927⟩, ⟨244, 59651, 6029⟩, ⟨246, 60647, 6113⟩,
  ⟨248, 61609, 6197⟩, ⟨250, 62507, 6277⟩, ⟨252, 63527, 6367⟩,
  ⟨254, 64679, 6469⟩]

def rows2 : List Point := [
  ⟨256, 65557, 6547⟩, ⟨258, 66569, 6637⟩, ⟨260, 67607, 6737⟩,
  ⟨262, 68687, 6827⟩, ⟨264, 69697, 6911⟩, ⟨266, 70843, 7013⟩,
  ⟨268, 71837, 7109⟩, ⟨270, 72901, 7207⟩, ⟨272, 74071, 7307⟩,
  ⟨274, 75211, 7411⟩, ⟨276, 76261, 7507⟩, ⟨278, 77377, 7603⟩,
  ⟨280, 78467, 7699⟩, ⟨282, 79559, 7793⟩, ⟨284, 80737, 7901⟩,
  ⟨286, 81919, 8009⟩, ⟨288, 83059, 8111⟩, ⟨290, 84211, 8209⟩,
  ⟨292, 85369, 8311⟩, ⟨294, 86579, 8419⟩, ⟨296, 87671, 8513⟩,
  ⟨298, 88867, 8609⟩, ⟨300, 90023, 8719⟩, ⟨302, 91309, 8831⟩,
  ⟨304, 92419, 8929⟩, ⟨306, 93683, 9043⟩, ⟨308, 94907, 9151⟩,
  ⟨310, 96293, 9277⟩, ⟨312, 97441, 9371⟩, ⟨314, 98597, 9467⟩,
  ⟨316, 99923, 9587⟩, ⟨318, 101161, 9689⟩, ⟨320, 102461, 9811⟩,
  ⟨322, 103913, 9923⟩, ⟨324, 105211, 10037⟩, ⟨326, 106307, 10133⟩,
  ⟨328, 107641, 10243⟩, ⟨330, 108929, 10357⟩, ⟨332, 110323, 10477⟩,
  ⟨334, 111653, 10589⟩, ⟨336, 112901, 10691⟩, ⟨338, 114547, 10831⟩,
  ⟨340, 115769, 10937⟩, ⟨342, 117023, 11047⟩, ⟨344, 118361, 11161⟩,
  ⟨346, 119771, 11279⟩, ⟨348, 121271, 11411⟩, ⟨350, 122533, 11527⟩,
  ⟨352, 124121, 11657⟩, ⟨354, 125507, 11777⟩, ⟨356, 126761, 11887⟩,
  ⟨358, 128257, 12007⟩, ⟨360, 129757, 12143⟩, ⟨362, 131071, 12251⟩,
  ⟨364, 132541, 12373⟩, ⟨366, 133963, 12491⟩, ⟨368, 135463, 12619⟩,
  ⟨370, 136979, 12757⟩, ⟨372, 138559, 12889⟩, ⟨374, 139907, 13001⟩,
  ⟨376, 141619, 13147⟩, ⟨378, 142939, 13259⟩, ⟨380, 144481, 13381⟩,
  ⟨382, 146051, 13513⟩]

def rows3 : List Point := [
  ⟨384, 147481, 13633⟩, ⟨386, 148997, 13757⟩, ⟨388, 150589, 13901⟩,
  ⟨390, 152311, 14051⟩, ⟨392, 153763, 14173⟩, ⟨394, 155377, 14303⟩,
  ⟨396, 156833, 14423⟩, ⟨398, 158449, 14557⟩, ⟨400, 160163, 14699⟩,
  ⟨402, 161639, 14821⟩, ⟨404, 163309, 14957⟩, ⟨406, 164963, 15091⟩,
  ⟨408, 166601, 15217⟩, ⟨410, 168143, 15349⟩, ⟨412, 169943, 15493⟩,
  ⟨414, 171467, 15619⟩, ⟨416, 173087, 15761⟩, ⟨418, 174799, 15901⟩,
  ⟨420, 176417, 16033⟩, ⟨422, 178289, 16183⟩, ⟨424, 179779, 16319⟩,
  ⟨426, 181501, 16451⟩, ⟨428, 183301, 16603⟩, ⟨430, 184967, 16741⟩,
  ⟨432, 186649, 16889⟩, ⟨434, 188369, 17029⟩, ⟨436, 190243, 17183⟩,
  ⟨438, 191911, 17321⟩, ⟨440, 193619, 17467⟩, ⟨442, 195401, 17609⟩,
  ⟨444, 197137, 17747⟩, ⟨446, 198959, 17903⟩, ⟨448, 200731, 18041⟩,
  ⟨450, 202591, 18191⟩, ⟨452, 204353, 18329⟩, ⟨454, 206191, 18481⟩,
  ⟨456, 208009, 18637⟩, ⟨458, 209789, 18787⟩, ⟨460, 211661, 18947⟩,
  ⟨462, 213467, 19087⟩, ⟨464, 215353, 19237⟩, ⟨466, 217207, 19379⟩,
  ⟨468, 219031, 19531⟩, ⟨470, 221021, 19697⟩, ⟨472, 222823, 19841⟩,
  ⟨474, 224711, 19997⟩, ⟨476, 226601, 20149⟩, ⟨478, 228733, 20323⟩,
  ⟨480, 230431, 20477⟩, ⟨482, 232391, 20627⟩, ⟨484, 234281, 20771⟩,
  ⟨486, 236209, 20921⟩, ⟨488, 238339, 21089⟩, ⟨490, 240283, 21247⟩,
  ⟨492, 242083, 21397⟩, ⟨494, 244147, 21557⟩, ⟨496, 246193, 21727⟩,
  ⟨498, 248057, 21881⟩, ⟨500, 250049, 22051⟩, ⟨502, 252319, 22229⟩,
  ⟨504, 254041, 22367⟩, ⟨506, 256057, 22531⟩, ⟨508, 258173, 22691⟩,
  ⟨510, 260207, 22853⟩]

def rows4 : List Point := [
  ⟨512, 262153, 23003⟩, ⟨514, 264283, 23173⟩, ⟨516, 266261, 23333⟩,
  ⟨518, 268661, 23531⟩, ⟨520, 270407, 23677⟩, ⟨522, 272581, 23857⟩,
  ⟨524, 274579, 24001⟩, ⟨526, 276721, 24181⟩, ⟨528, 278981, 24359⟩,
  ⟨530, 280913, 24509⟩, ⟨532, 283111, 24691⟩, ⟨534, 285191, 24859⟩,
  ⟨536, 287501, 25031⟩, ⟨538, 289453, 25183⟩, ⟨540, 291619, 25357⟩,
  ⟨542, 293861, 25523⟩, ⟨544, 296017, 25693⟩, ⟨546, 298247, 25867⟩,
  ⟨548, 300317, 26021⟩, ⟨550, 302593, 26203⟩, ⟨552, 304763, 26387⟩,
  ⟨554, 307019, 26573⟩, ⟨556, 309167, 26737⟩, ⟨558, 311569, 26921⟩,
  ⟨560, 313699, 27091⟩, ⟨562, 315961, 27271⟩, ⟨564, 318137, 27449⟩,
  ⟨566, 320431, 27647⟩, ⟨568, 322633, 27823⟩, ⟨570, 324901, 27997⟩,
  ⟨572, 327247, 28181⟩, ⟨574, 329773, 28387⟩, ⟨576, 331777, 28547⟩,
  ⟨578, 334133, 28729⟩, ⟨580, 336491, 28909⟩, ⟨582, 338773, 29101⟩,
  ⟨584, 341287, 29287⟩, ⟨586, 343631, 29473⟩, ⟨588, 345791, 29641⟩,
  ⟨590, 348217, 29833⟩, ⟨592, 350503, 30011⟩, ⟨594, 352841, 30203⟩,
  ⟨596, 355339, 30403⟩, ⟨598, 357671, 30577⟩, ⟨600, 360071, 30763⟩,
  ⟨602, 362407, 30941⟩, ⟨604, 364979, 31139⟩, ⟨606, 367261, 31327⟩,
  ⟨608, 369851, 31511⟩, ⟨610, 372269, 31687⟩, ⟨612, 374681, 31873⟩,
  ⟨614, 377129, 32077⟩, ⟨616, 379499, 32257⟩, ⟨618, 381937, 32443⟩,
  ⟨620, 384509, 32647⟩, ⟨622, 386887, 32831⟩, ⟨624, 389513, 33023⟩,
  ⟨626, 391939, 33223⟩, ⟨628, 394759, 33457⟩, ⟨630, 396943, 33617⟩,
  ⟨632, 399583, 33827⟩, ⟨634, 401957, 33997⟩, ⟨636, 404827, 34211⟩,
  ⟨638, 407177, 34381⟩]

def rows5 : List Point := [
  ⟨640, 409691, 34583⟩, ⟨642, 412457, 34807⟩, ⟨644, 414767, 34981⟩,
  ⟨646, 417643, 35201⟩, ⟨648, 420037, 35393⟩, ⟨650, 422701, 35591⟩,
  ⟨652, 425251, 35797⟩, ⟨654, 427781, 35983⟩, ⟨656, 430411, 36187⟩,
  ⟨658, 433357, 36433⟩, ⟨660, 435751, 36629⟩, ⟨662, 438271, 36809⟩,
  ⟨664, 440911, 37013⟩, ⟨666, 443753, 37243⟩, ⟨668, 446353, 37441⟩,
  ⟨670, 449107, 37633⟩, ⟨672, 451681, 37847⟩, ⟨674, 454379, 38039⟩,
  ⟨676, 456979, 38237⟩, ⟨678, 459791, 38447⟩, ⟨680, 462493, 38639⟩,
  ⟨682, 465187, 38861⟩, ⟨684, 468121, 39079⟩, ⟨686, 470791, 39293⟩,
  ⟨688, 473497, 39499⟩, ⟨690, 476137, 39719⟩, ⟨692, 478937, 39929⟩,
  ⟨694, 481847, 40151⟩, ⟨696, 484447, 40351⟩, ⟨698, 487211, 40543⟩,
  ⟨700, 490033, 40771⟩, ⟨702, 493049, 40993⟩, ⟨704, 495617, 41203⟩,
  ⟨706, 498439, 41413⟩, ⟨708, 501317, 41647⟩, ⟨710, 504139, 41843⟩,
  ⟨712, 507049, 42071⟩, ⟨714, 509863, 42281⟩, ⟨716, 512657, 42487⟩,
  ⟨718, 515563, 42703⟩, ⟨720, 518447, 42943⟩, ⟨722, 521309, 43159⟩,
  ⟨724, 524309, 43391⟩, ⟨726, 527123, 43613⟩, ⟨728, 530333, 43853⟩,
  ⟨730, 533003, 44053⟩, ⟨732, 535849, 44257⟩, ⟨734, 538823, 44491⟩,
  ⟨736, 541711, 44701⟩, ⟨738, 544723, 44927⟩, ⟨740, 547609, 45139⟩,
  ⟨742, 550703, 45377⟩, ⟨744, 553627, 45599⟩, ⟨746, 556639, 45817⟩,
  ⟨748, 559679, 46049⟩, ⟨750, 562537, 46261⟩, ⟨752, 565511, 46489⟩,
  ⟨754, 568783, 46723⟩, ⟨756, 571759, 46957⟩, ⟨758, 574741, 47189⟩,
  ⟨760, 577601, 47407⟩, ⟨762, 580733, 47639⟩]

def rows6 : List Point := [
  ⟨764, 583859, 47881⟩, ⟨766, 586841, 48109⟩, ⟨768, 589829, 48341⟩,
  ⟨770, 592919, 48563⟩, ⟨772, 596081, 48809⟩, ⟨774, 599087, 49031⟩,
  ⟨776, 602321, 49277⟩, ⟨778, 605593, 49523⟩, ⟨780, 608459, 49739⟩,
  ⟨782, 611839, 49991⟩, ⟨784, 614683, 50207⟩, ⟨786, 617801, 50459⟩,
  ⟨788, 621241, 50707⟩, ⟨790, 624199, 50923⟩, ⟨792, 627349, 51151⟩,
  ⟨794, 630613, 51383⟩, ⟨796, 633653, 51613⟩, ⟨798, 636851, 51859⟩,
  ⟨800, 640049, 52081⟩, ⟨802, 643303, 52313⟩, ⟨804, 646543, 52561⟩,
  ⟨806, 649739, 52807⟩, ⟨808, 652957, 53047⟩, ⟨810, 656141, 53279⟩,
  ⟨812, 659531, 53527⟩, ⟨814, 662771, 53773⟩, ⟨816, 666167, 54037⟩,
  ⟨818, 669247, 54251⟩, ⟨820, 672443, 54497⟩, ⟨822, 675863, 54751⟩,
  ⟨824, 679039, 54983⟩, ⟨826, 682337, 55243⟩, ⟨828, 685697, 55487⟩,
  ⟨830, 688957, 55733⟩, ⟨832, 692401, 55987⟩, ⟨834, 695689, 56237⟩,
  ⟨836, 698903, 56467⟩, ⟨838, 702283, 56711⟩, ⟨840, 705827, 56983⟩,
  ⟨842, 709211, 57241⟩, ⟨844, 712427, 57487⟩, ⟨846, 715727, 57727⟩,
  ⟨848, 719197, 57973⟩, ⟨850, 722539, 58229⟩, ⟨852, 725929, 58481⟩,
  ⟨854, 729403, 58741⟩, ⟨856, 732817, 58991⟩, ⟨858, 736381, 59263⟩,
  ⟨860, 739649, 59509⟩, ⟨862, 743047, 59747⟩, ⟨864, 746749, 59999⟩,
  ⟨866, 750157, 60251⟩, ⟨868, 753439, 60493⟩]

def rows7 : List Point := [
  ⟨870, 757063, 60757⟩, ⟨872, 760607, 61027⟩, ⟨874, 764003, 61283⟩,
  ⟨876, 767443, 61543⟩, ⟨878, 771019, 61813⟩, ⟨880, 774577, 62071⟩,
  ⟨882, 778081, 62323⟩, ⟨884, 781493, 62581⟩, ⟨886, 785159, 62851⟩,
  ⟨888, 788659, 63113⟩, ⟨890, 792119, 63367⟩, ⟨892, 795827, 63647⟩,
  ⟨894, 799333, 63901⟩, ⟨896, 802979, 64171⟩, ⟨898, 806447, 64433⟩,
  ⟨900, 810137, 64693⟩, ⟨902, 813613, 64951⟩, ⟨904, 817603, 65239⟩,
  ⟨906, 821063, 65497⟩, ⟨908, 824531, 65761⟩, ⟨910, 828131, 66037⟩,
  ⟨912, 831799, 66301⟩, ⟨914, 835553, 66569⟩, ⟨916, 839369, 66841⟩,
  ⟨918, 842887, 67103⟩, ⟨920, 846661, 67369⟩, ⟨922, 850147, 67631⟩,
  ⟨924, 853819, 67891⟩, ⟨926, 857581, 68171⟩, ⟨928, 861191, 68437⟩,
  ⟨930, 864947, 68711⟩, ⟨932, 868663, 68993⟩, ⟨934, 873079, 69313⟩,
  ⟨936, 876103, 69539⟩, ⟨938, 879961, 69821⟩, ⟨940, 883703, 70099⟩,
  ⟨942, 887533, 70373⟩, ⟨944, 891239, 70639⟩, ⟨946, 895003, 70919⟩,
  ⟨948, 898921, 71209⟩, ⟨950, 902719, 71471⟩, ⟨952, 906431, 71741⟩,
  ⟨954, 910201, 72043⟩, ⟨956, 914239, 72307⟩, ⟨958, 917831, 72577⟩,
  ⟨960, 921737, 72859⟩, ⟨962, 925937, 73181⟩]

def rows8 : List Point := [
  ⟨964, 929459, 73433⟩, ⟨966, 933199, 73699⟩, ⟨968, 937373, 73999⟩,
  ⟨970, 940931, 74257⟩, ⟨972, 944857, 74551⟩, ⟨974, 948847, 74821⟩,
  ⟨976, 952741, 75109⟩, ⟨978, 956521, 75377⟩, ⟨980, 960521, 75653⟩,
  ⟨982, 964661, 75967⟩, ⟨984, 968329, 76231⟩, ⟨986, 972373, 76537⟩,
  ⟨988, 976309, 76819⟩, ⟨990, 980197, 77081⟩, ⟨992, 984127, 77359⟩,
  ⟨994, 988069, 77641⟩, ⟨996, 992021, 77929⟩, ⟨998, 996271, 78229⟩,
  ⟨1000, 1000159, 78509⟩, ⟨1002, 1004077, 78809⟩, ⟨1004, 1008041, 79103⟩,
  ⟨1006, 1012079, 79393⟩, ⟨1008, 1016083, 79691⟩, ⟨1010, 1020157, 79987⟩,
  ⟨1012, 1024207, 80279⟩, ⟨1014, 1028579, 80599⟩, ⟨1016, 1032259, 80849⟩,
  ⟨1018, 1036339, 81157⟩, ⟨1020, 1040483, 81439⟩, ⟨1022, 1044689, 81749⟩,
  ⟨1024, 1048627, 82031⟩, ⟨1026, 1053061, 82339⟩, ⟨1028, 1056829, 82609⟩,
  ⟨1030, 1061033, 82903⟩, ⟨1032, 1065209, 83203⟩, ⟨1034, 1069349, 83497⟩,
  ⟨1036, 1073399, 83791⟩, ⟨1038, 1077533, 84089⟩, ⟨1040, 1081721, 84401⟩,
  ⟨1042, 1085857, 84691⟩, ⟨1044, 1090003, 84977⟩, ⟨1046, 1094129, 85297⟩,
  ⟨1048, 1098373, 85601⟩]

def rows9 : List Point := [
  ⟨1050, 1102571, 85903⟩, ⟨1052, 1106741, 86209⟩, ⟨1054, 1111043, 86531⟩,
  ⟨1056, 1115267, 86837⟩, ⟨1058, 1119473, 87133⟩, ⟨1060, 1123621, 87421⟩,
  ⟨1062, 1128091, 87739⟩, ⟨1064, 1132567, 88069⟩, ⟨1066, 1136741, 88379⟩,
  ⟨1068, 1140721, 88651⟩, ⟨1070, 1144973, 88951⟩, ⟨1072, 1149469, 89261⟩,
  ⟨1074, 1153487, 89561⟩, ⟨1076, 1158071, 89891⟩, ⟨1078, 1162193, 90191⟩,
  ⟨1080, 1166413, 90511⟩, ⟨1082, 1170853, 90833⟩, ⟨1084, 1175099, 91127⟩,
  ⟨1086, 1179491, 91453⟩, ⟨1088, 1183771, 91771⟩, ⟨1090, 1188307, 92107⟩,
  ⟨1092, 1192589, 92413⟩, ⟨1094, 1196927, 92717⟩, ⟨1096, 1201601, 93047⟩,
  ⟨1098, 1205653, 93319⟩, ⟨1100, 1210169, 93629⟩, ⟨1102, 1214441, 93949⟩,
  ⟨1104, 1218941, 94273⟩, ⟨1106, 1223357, 94583⟩, ⟨1108, 1227769, 94889⟩,
  ⟨1110, 1232243, 95213⟩, ⟨1112, 1236757, 95507⟩, ⟨1114, 1240999, 95813⟩,
  ⟨1116, 1245623, 96137⟩, ⟨1118, 1249999, 96469⟩, ⟨1120, 1254427, 96769⟩,
  ⟨1122, 1259047, 97117⟩, ⟨1124, 1263463, 97429⟩, ⟨1126, 1268147, 97771⟩,
  ⟨1128, 1272653, 98101⟩]

def rows10 : List Point := [
  ⟨1130, 1277099, 98407⟩, ⟨1132, 1281521, 98711⟩, ⟨1134, 1286081, 99041⟩,
  ⟨1136, 1290503, 99367⟩, ⟨1138, 1295137, 99679⟩, ⟨1140, 1299763, 100003⟩,
  ⟨1142, 1304239, 100333⟩, ⟨1144, 1308883, 100649⟩, ⟨1146, 1313579, 100981⟩,
  ⟨1148, 1317961, 101293⟩, ⟨1150, 1322557, 101627⟩, ⟨1152, 1327159, 101957⟩,
  ⟨1154, 1332127, 102293⟩, ⟨1156, 1336399, 102593⟩, ⟨1158, 1341017, 102929⟩,
  ⟨1160, 1346119, 103289⟩, ⟨1162, 1350317, 103567⟩, ⟨1164, 1355021, 103903⟩,
  ⟨1166, 1359641, 104231⟩, ⟨1168, 1364401, 104579⟩, ⟨1170, 1369153, 104911⟩,
  ⟨1172, 1373761, 105227⟩, ⟨1174, 1378277, 105563⟩, ⟨1176, 1383043, 105899⟩,
  ⟨1178, 1387943, 106243⟩, ⟨1180, 1393019, 106591⟩, ⟨1182, 1397161, 106907⟩,
  ⟨1184, 1401937, 107251⟩, ⟨1186, 1406849, 107581⟩, ⟨1188, 1411637, 107923⟩,
  ⟨1190, 1416167, 108233⟩, ⟨1192, 1420921, 108553⟩, ⟨1194, 1425733, 108893⟩,
  ⟨1196, 1430419, 109229⟩, ⟨1198, 1435219, 109589⟩, ⟨1200, 1440211, 109937⟩,
  ⟨1202, 1444873, 110261⟩]

def rows11 : List Point := [
  ⟨1204, 1449619, 110603⟩, ⟨1206, 1454521, 110947⟩, ⟨1208, 1459537, 111301⟩,
  ⟨1210, 1464149, 111637⟩, ⟨1212, 1468967, 111973⟩, ⟨1214, 1474049, 112327⟩,
  ⟨1216, 1478777, 112657⟩, ⟨1218, 1483633, 113011⟩, ⟨1220, 1488467, 113341⟩,
  ⟨1222, 1493573, 113717⟩, ⟨1224, 1498213, 114041⟩, ⟨1226, 1503401, 114407⟩,
  ⟨1228, 1508047, 114743⟩, ⟨1230, 1513019, 115099⟩, ⟨1232, 1518089, 115459⟩,
  ⟨1234, 1522837, 115777⟩, ⟨1236, 1527899, 116131⟩, ⟨1238, 1532849, 116461⟩,
  ⟨1240, 1537621, 116797⟩, ⟨1242, 1542889, 117163⟩, ⟨1244, 1547677, 117497⟩,
  ⟨1246, 1552561, 117839⟩, ⟨1248, 1557667, 118211⟩, ⟨1250, 1562543, 118543⟩,
  ⟨1252, 1567549, 118901⟩, ⟨1254, 1572521, 119243⟩, ⟨1256, 1577759, 119611⟩,
  ⟨1258, 1582937, 119953⟩, ⟨1260, 1587679, 120277⟩, ⟨1262, 1592663, 120619⟩,
  ⟨1264, 1597723, 120977⟩, ⟨1266, 1602863, 121343⟩, ⟨1268, 1607923, 121711⟩,
  ⟨1270, 1612931, 122051⟩, ⟨1272, 1618049, 122399⟩]

def rows12 : List Point := [
  ⟨1274, 1623157, 122761⟩, ⟨1276, 1628183, 123127⟩, ⟨1278, 1633337, 123491⟩,
  ⟨1280, 1638649, 123853⟩, ⟨1282, 1643539, 124181⟩, ⟨1284, 1648697, 124541⟩,
  ⟨1286, 1653901, 124909⟩, ⟨1288, 1658989, 125269⟩, ⟨1290, 1664279, 125627⟩,
  ⟨1292, 1669331, 126001⟩, ⟨1294, 1674473, 126349⟩, ⟨1296, 1679681, 126733⟩,
  ⟨1298, 1684951, 127079⟩, ⟨1300, 1690229, 127447⟩, ⟨1302, 1695437, 127807⟩,
  ⟨1304, 1700441, 128173⟩, ⟨1306, 1705889, 128549⟩, ⟨1308, 1710881, 128903⟩,
  ⟨1310, 1716241, 129263⟩, ⟨1312, 1721521, 129629⟩, ⟨1314, 1726969, 130003⟩,
  ⟨1316, 1731937, 130337⟩, ⟨1318, 1737647, 130729⟩, ⟨1320, 1742423, 131063⟩,
  ⟨1322, 1747699, 131437⟩, ⟨1324, 1753093, 131837⟩, ⟨1326, 1758437, 132199⟩,
  ⟨1328, 1763611, 132523⟩, ⟨1330, 1769099, 132911⟩, ⟨1332, 1774271, 133271⟩,
  ⟨1334, 1779649, 133649⟩, ⟨1336, 1785079, 134033⟩, ⟨1338, 1790539, 134399⟩]

def rows13 : List Point := [
  ⟨1340, 1795793, 134777⟩, ⟨1342, 1801039, 135151⟩, ⟨1344, 1806341, 135511⟩,
  ⟨1346, 1811731, 135893⟩, ⟨1348, 1817279, 136273⟩, ⟨1350, 1822939, 136649⟩,
  ⟨1352, 1828093, 137029⟩, ⟨1354, 1833317, 137399⟩, ⟨1356, 1838983, 137771⟩,
  ⟨1358, 1844207, 138139⟩, ⟨1360, 1850053, 138547⟩, ⟨1362, 1855253, 138917⟩,
  ⟨1364, 1860583, 139291⟩, ⟨1366, 1866043, 139681⟩, ⟨1368, 1871459, 140053⟩,
  ⟨1370, 1877087, 140443⟩, ⟨1372, 1882519, 140827⟩, ⟨1374, 1888043, 141199⟩,
  ⟨1376, 1893427, 141587⟩, ⟨1378, 1899059, 141971⟩, ⟨1380, 1904473, 142327⟩,
  ⟨1382, 1910177, 142733⟩, ⟨1384, 1915483, 143107⟩, ⟨1386, 1921021, 143489⟩,
  ⟨1388, 1926569, 143873⟩, ⟨1390, 1932107, 144271⟩, ⟨1392, 1937959, 144659⟩,
  ⟨1394, 1943257, 145037⟩, ⟨1396, 1948909, 145441⟩, ⟨1398, 1954489, 145819⟩,
  ⟨1400, 1960061, 146191⟩]

def rows14 : List Point := [
  ⟨1402, 1965709, 146581⟩, ⟨1404, 1971251, 146941⟩, ⟨1406, 1976917, 147319⟩,
  ⟨1408, 1982509, 147709⟩, ⟨1410, 1988423, 148123⟩, ⟨1412, 1993933, 148501⟩,
  ⟨1414, 1999661, 148913⟩, ⟨1416, 2005103, 149287⟩, ⟨1418, 2010733, 149689⟩,
  ⟨1420, 2016407, 150089⟩, ⟨1422, 2022329, 150497⟩, ⟨1424, 2027843, 150869⟩,
  ⟨1426, 2033527, 151273⟩, ⟨1428, 2039423, 151667⟩, ⟨1430, 2045129, 152063⟩,
  ⟨1432, 2050817, 152441⟩, ⟨1434, 2056459, 152819⟩, ⟨1436, 2062547, 153247⟩,
  ⟨1438, 2067937, 153623⟩, ⟨1440, 2073823, 154027⟩, ⟨1442, 2079481, 154409⟩,
  ⟨1444, 2085151, 154789⟩, ⟨1446, 2091151, 155201⟩, ⟨1448, 2096737, 155579⟩,
  ⟨1450, 2102797, 156007⟩, ⟨1452, 2108669, 156419⟩, ⟨1454, 2114323, 156797⟩,
  ⟨1456, 2120017, 157189⟩, ⟨1458, 2125801, 157579⟩, ⟨1460, 2131669, 157991⟩]

def rows15 : List Point := [
  ⟨1462, 2137493, 158393⟩, ⟨1464, 2143319, 158791⟩, ⟨1466, 2149249, 159209⟩,
  ⟨1468, 2155273, 159617⟩, ⟨1470, 2160913, 160019⟩, ⟨1472, 2167003, 160423⟩,
  ⟨1474, 2172721, 160817⟩, ⟨1476, 2178643, 161233⟩, ⟨1478, 2184631, 161627⟩,
  ⟨1480, 2190679, 162053⟩, ⟨1482, 2196413, 162439⟩, ⟨1484, 2202359, 162821⟩,
  ⟨1486, 2208337, 163243⟩, ⟨1488, 2214221, 163643⟩, ⟨1490, 2220271, 164039⟩,
  ⟨1492, 2226221, 164443⟩, ⟨1494, 2232463, 164881⟩, ⟨1496, 2238311, 165287⟩,
  ⟨1498, 2244163, 165673⟩, ⟨1500, 2250397, 166099⟩, ⟨1502, 2256017, 166487⟩,
  ⟨1504, 2262067, 166919⟩, ⟨1506, 2268143, 167339⟩, ⟨1508, 2274121, 167771⟩,
  ⟨1510, 2280413, 168193⟩, ⟨1512, 2286749, 168599⟩, ⟨1514, 2292391, 168991⟩,
  ⟨1516, 2298389, 169399⟩, ⟨1518, 2304349, 169817⟩]

def rows16 : List Point := [
  ⟨1520, 2310431, 170227⟩, ⟨1522, 2316511, 170633⟩, ⟨1524, 2322767, 171043⟩,
  ⟨1526, 2328947, 171467⟩, ⟨1528, 2334863, 171863⟩, ⟨1530, 2340979, 172279⟩,
  ⟨1532, 2347031, 172673⟩, ⟨1534, 2353369, 173099⟩, ⟨1536, 2359471, 173531⟩,
  ⟨1538, 2365829, 173969⟩, ⟨1540, 2371739, 174367⟩, ⟨1542, 2377789, 174773⟩,
  ⟨1544, 2384153, 175211⟩, ⟨1546, 2390117, 175633⟩, ⟨1548, 2396423, 176041⟩,
  ⟨1550, 2402501, 176461⟩, ⟨1552, 2408869, 176887⟩, ⟨1554, 2414927, 177301⟩,
  ⟨1556, 2421311, 177739⟩, ⟨1558, 2427599, 178169⟩, ⟨1560, 2433689, 178567⟩,
  ⟨1562, 2439881, 178973⟩, ⟨1564, 2446291, 179429⟩, ⟨1566, 2452477, 179849⟩,
  ⟨1568, 2458747, 180281⟩, ⟨1570, 2465167, 180731⟩, ⟨1572, 2471407, 181141⟩,
  ⟨1574, 2477611, 181549⟩]

def rows17 : List Point := [
  ⟨1576, 2483861, 181967⟩, ⟨1578, 2490283, 182417⟩, ⟨1580, 2496643, 182839⟩,
  ⟨1582, 2502767, 183263⟩, ⟨1584, 2509141, 183691⟩, ⟨1586, 2515517, 184133⟩,
  ⟨1588, 2522017, 184553⟩, ⟨1590, 2528261, 184993⟩, ⟨1592, 2534551, 185429⟩,
  ⟨1594, 2540849, 185849⟩, ⟨1596, 2547469, 186283⟩, ⟨1598, 2553611, 186707⟩,
  ⟨1600, 2560057, 187139⟩, ⟨1602, 2566481, 187573⟩, ⟨1604, 2572859, 188017⟩,
  ⟨1606, 2579389, 188473⟩, ⟨1608, 2585707, 188911⟩, ⟨1610, 2592221, 189347⟩,
  ⟨1612, 2598779, 189797⟩, ⟨1614, 2605013, 190207⟩, ⟨1616, 2611513, 190633⟩,
  ⟨1618, 2617961, 191089⟩, ⟨1620, 2624437, 191519⟩, ⟨1622, 2630923, 191953⟩,
  ⟨1624, 2637581, 192407⟩, ⟨1626, 2644063, 192847⟩, ⟨1628, 2650603, 193301⟩]

def rows18 : List Point := [
  ⟨1630, 2656991, 193741⟩, ⟨1632, 2663429, 194167⟩, ⟨1634, 2670667, 194647⟩,
  ⟨1636, 2676539, 195047⟩, ⟨1638, 2683061, 195479⟩, ⟨1640, 2689601, 195931⟩,
  ⟨1642, 2696203, 196387⟩, ⟨1644, 2702809, 196831⟩, ⟨1646, 2709569, 197293⟩,
  ⟨1648, 2716159, 197741⟩, ⟨1650, 2722541, 198173⟩, ⟨1652, 2729227, 198613⟩,
  ⟨1654, 2735717, 199039⟩, ⟨1656, 2742343, 199487⟩, ⟨1658, 2748973, 199933⟩,
  ⟨1660, 2755721, 200371⟩, ⟨1662, 2762479, 200843⟩, ⟨1664, 2768933, 201281⟩,
  ⟨1666, 2775637, 201731⟩, ⟨1668, 2782523, 202183⟩, ⟨1670, 2788939, 202613⟩,
  ⟨1672, 2796587, 203117⟩, ⟨1674, 2802593, 203531⟩, ⟨1676, 2808997, 203977⟩,
  ⟨1678, 2815861, 204461⟩, ⟨1680, 2822423, 204917⟩]

def rows19 : List Point := [
  ⟨1682, 2829251, 205357⟩, ⟨1684, 2835941, 205837⟩, ⟨1686, 2842649, 206291⟩,
  ⟨1688, 2849479, 206749⟩, ⟨1690, 2856107, 207199⟩, ⟨1692, 2862947, 207643⟩,
  ⟨1694, 2869759, 208099⟩, ⟨1696, 2876609, 208553⟩, ⟨1698, 2883233, 208993⟩,
  ⟨1700, 2890003, 209449⟩, ⟨1702, 2897093, 209917⟩, ⟨1704, 2903717, 210359⟩,
  ⟨1706, 2910499, 210823⟩, ⟨1708, 2917403, 211271⟩, ⟨1710, 2924231, 211741⟩,
  ⟨1712, 2931113, 212203⟩, ⟨1714, 2938069, 212669⟩, ⟨1716, 2944673, 213097⟩,
  ⟨1718, 2951873, 213589⟩, ⟨1720, 2958427, 214003⟩, ⟨1722, 2965363, 214481⟩,
  ⟨1724, 2972183, 214939⟩, ⟨1726, 2979149, 215399⟩, ⟨1728, 2986201, 215893⟩,
  ⟨1730, 2993131, 216347⟩]

def rows20 : List Point := [
  ⟨1732, 2999831, 216803⟩, ⟨1734, 3006793, 217271⟩, ⟨1736, 3013783, 217747⟩,
  ⟨1738, 3020911, 218213⟩, ⟨1740, 3027901, 218677⟩, ⟨1742, 3034771, 219133⟩,
  ⟨1744, 3041663, 219577⟩, ⟨1746, 3048761, 220057⟩, ⟨1748, 3055651, 220511⟩,
  ⟨1750, 3062531, 220973⟩, ⟨1752, 3069863, 221447⟩, ⟨1754, 3076817, 221941⟩,
  ⟨1756, 3083767, 222403⟩, ⟨1758, 3090679, 222883⟩, ⟨1760, 3097883, 223361⟩,
  ⟨1762, 3104951, 223823⟩, ⟨1764, 3111821, 224291⟩, ⟨1766, 3118847, 224771⟩,
  ⟨1768, 3126023, 225241⟩, ⟨1770, 3133183, 225721⟩, ⟨1772, 3140113, 226183⟩,
  ⟨1774, 3147083, 226637⟩, ⟨1776, 3154201, 227131⟩, ⟨1778, 3161309, 227597⟩]

def rows21 : List Point := [
  ⟨1780, 3168757, 228097⟩, ⟨1782, 3175561, 228559⟩, ⟨1784, 3182657, 229027⟩,
  ⟨1786, 3189899, 229529⟩, ⟨1788, 3196957, 230003⟩, ⟨1790, 3204139, 230507⟩,
  ⟨1792, 3211433, 230999⟩, ⟨1794, 3218503, 231479⟩, ⟨1796, 3225823, 231961⟩,
  ⟨1798, 3232837, 232433⟩, ⟨1800, 3240131, 232937⟩, ⟨1802, 3247367, 233407⟩,
  ⟨1804, 3254579, 233879⟩, ⟨1806, 3261967, 234383⟩, ⟨1808, 3268891, 234847⟩,
  ⟨1810, 3276283, 235337⟩, ⟨1812, 3283433, 235811⟩, ⟨1814, 3290641, 236297⟩,
  ⟨1816, 3297907, 236779⟩, ⟨1818, 3305447, 237257⟩, ⟨1820, 3312451, 237737⟩,
  ⟨1822, 3319831, 238223⟩, ⟨1824, 3327061, 238709⟩, ⟨1826, 3334673, 239201⟩]

def rows22 : List Point := [
  ⟨1828, 3341813, 239689⟩, ⟨1830, 3349097, 240169⟩, ⟨1832, 3356267, 240631⟩,
  ⟨1834, 3363587, 241079⟩, ⟨1836, 3370907, 241603⟩, ⟨1838, 3378317, 242101⟩,
  ⟨1840, 3385817, 242591⟩, ⟨1842, 3393107, 243073⟩, ⟨1844, 3400589, 243577⟩,
  ⟨1846, 3408179, 244087⟩, ⟨1848, 3415343, 244583⟩, ⟨1850, 3422707, 245071⟩,
  ⟨1852, 3430123, 245561⟩, ⟨1854, 3437597, 246073⟩, ⟨1856, 3444817, 246569⟩,
  ⟨1858, 3452431, 247067⟩, ⟨1860, 3459851, 247547⟩, ⟨1862, 3467251, 248021⟩,
  ⟨1864, 3474533, 248509⟩, ⟨1866, 3482029, 248981⟩, ⟨1868, 3489503, 249449⟩,
  ⟨1870, 3496901, 249947⟩, ⟨1872, 3504437, 250441⟩]

def rows23 : List Point := [
  ⟨1874, 3512189, 250949⟩, ⟨1876, 3519521, 251429⟩, ⟨1878, 3526931, 251893⟩,
  ⟨1880, 3534469, 252401⟩, ⟨1882, 3542009, 252887⟩, ⟨1884, 3549461, 253381⟩,
  ⟨1886, 3556999, 253879⟩, ⟨1888, 3564569, 254377⟩, ⟨1890, 3572243, 254899⟩,
  ⟨1892, 3579679, 255371⟩, ⟨1894, 3587317, 255887⟩, ⟨1896, 3595079, 256391⟩,
  ⟨1898, 3602581, 256901⟩, ⟨1900, 3610303, 257437⟩, ⟨1902, 3617711, 257947⟩,
  ⟨1904, 3625429, 258469⟩, ⟨1906, 3632929, 258967⟩, ⟨1908, 3640471, 259453⟩,
  ⟨1910, 3648101, 259949⟩, ⟨1912, 3655921, 260441⟩, ⟨1914, 3663427, 260941⟩,
  ⟨1916, 3671117, 261451⟩, ⟨1918, 3678791, 261983⟩]

def rows24 : List Point := [
  ⟨1920, 3686549, 262489⟩, ⟨1922, 3694393, 263009⟩, ⟨1924, 3701783, 263519⟩,
  ⟨1926, 3709577, 264029⟩, ⟨1928, 3717209, 264527⟩, ⟨1930, 3725347, 265079⟩,
  ⟨1932, 3732919, 265607⟩, ⟨1934, 3740437, 266093⟩, ⟨1936, 3748189, 266587⟩,
  ⟨1938, 3756143, 267131⟩, ⟨1940, 3763609, 267593⟩, ⟨1942, 3771751, 268123⟩,
  ⟨1944, 3779159, 268613⟩, ⟨1946, 3787031, 269141⟩, ⟨1948, 3794711, 269623⟩,
  ⟨1950, 3802621, 270157⟩, ⟨1952, 3810461, 270679⟩, ⟨1954, 3818209, 271211⟩,
  ⟨1956, 3826337, 271753⟩, ⟨1958, 3833899, 272249⟩, ⟨1960, 3841619, 272761⟩,
  ⟨1962, 3849479, 273289⟩]

def rows25 : List Point := [
  ⟨1964, 3857369, 273797⟩, ⟨1966, 3865523, 274333⟩, ⟨1968, 3873041, 274811⟩,
  ⟨1970, 3881029, 275339⟩, ⟨1972, 3889253, 275881⟩, ⟨1974, 3896777, 276401⟩,
  ⟨1976, 3904699, 276901⟩, ⟨1978, 3912497, 277429⟩, ⟨1980, 3920629, 277961⟩,
  ⟨1982, 3928367, 278479⟩, ⟨1984, 3936307, 279001⟩, ⟨1986, 3944387, 279541⟩,
  ⟨1988, 3952189, 280069⟩, ⟨1990, 3960373, 280583⟩, ⟨1992, 3968219, 281081⟩,
  ⟨1994, 3976099, 281609⟩, ⟨1996, 3984031, 282127⟩, ⟨1998, 3992381, 282661⟩,
  ⟨2000, 4000189, 283159⟩, ⟨2002, 4008097, 283687⟩, ⟨2004, 4016219, 284227⟩,
  ⟨2006, 4024037, 284741⟩]

def rows26 : List Point := [
  ⟨2008, 4032221, 285281⟩, ⟨2010, 4040173, 285823⟩, ⟨2012, 4048171, 286367⟩,
  ⟨2014, 4056971, 286927⟩, ⟨2016, 4064639, 287437⟩, ⟨2018, 4072337, 287933⟩,
  ⟨2020, 4080463, 288493⟩, ⟨2022, 4088521, 289019⟩, ⟨2024, 4096721, 289559⟩,
  ⟨2026, 4104869, 290083⟩, ⟨2028, 4112881, 290621⟩, ⟨2030, 4121149, 291143⟩,
  ⟨2032, 4129063, 291661⟩, ⟨2034, 4137527, 292181⟩, ⟨2036, 4145341, 292703⟩,
  ⟨2038, 4153753, 293257⟩, ⟨2040, 4161673, 293791⟩, ⟨2042, 4169827, 294337⟩,
  ⟨2044, 4178093, 294859⟩, ⟨2046, 4186123, 295411⟩, ⟨2048, 4194329, 295949⟩]

def rows27 : List Point := [
  ⟨2050, 4202773, 296503⟩, ⟨2052, 4210967, 297049⟩, ⟨2054, 4219211, 297581⟩,
  ⟨2056, 4227887, 298153⟩, ⟨2058, 4235591, 298651⟩, ⟨2060, 4243607, 299171⟩,
  ⟨2062, 4251847, 299711⟩, ⟨2064, 4260461, 300277⟩, ⟨2066, 4268401, 300787⟩,
  ⟨2068, 4276799, 301331⟩, ⟨2070, 4285163, 301867⟩, ⟨2072, 4293361, 302399⟩,
  ⟨2074, 4301701, 302941⟩, ⟨2076, 4310071, 303491⟩, ⟨2078, 4318099, 304021⟩,
  ⟨2080, 4326473, 304553⟩, ⟨2082, 4334801, 305101⟩, ⟨2084, 4343363, 305663⟩,
  ⟨2086, 4351619, 306191⟩, ⟨2088, 4360009, 306727⟩, ⟨2090, 4368151, 307253⟩]

def rows28 : List Point := [
  ⟨2092, 4376527, 307817⟩, ⟨2094, 4385027, 308383⟩, ⟨2096, 4393481, 308923⟩,
  ⟨2098, 4401653, 309437⟩, ⟨2100, 4410019, 309977⟩, ⟨2102, 4418459, 310547⟩,
  ⟨2104, 4426957, 311123⟩, ⟨2106, 4435381, 311677⟩, ⟨2108, 4443689, 312253⟩,
  ⟨2110, 4452683, 312839⟩, ⟨2112, 4460741, 313373⟩, ⟨2114, 4469131, 313921⟩,
  ⟨2116, 4477813, 314491⟩, ⟨2118, 4485967, 315037⟩, ⟨2120, 4494463, 315589⟩,
  ⟨2122, 4502903, 316139⟩, ⟨2124, 4511491, 316697⟩, ⟨2126, 4520237, 317257⟩,
  ⟨2128, 4528507, 317783⟩, ⟨2130, 4536929, 318323⟩]

def rows29 : List Point := [
  ⟨2132, 4545551, 318881⟩, ⟨2134, 4553981, 319439⟩, ⟨2136, 4562627, 319993⟩,
  ⟨2138, 4571573, 320591⟩, ⟨2140, 4579951, 321143⟩, ⟨2142, 4588289, 321679⟩,
  ⟨2144, 4596847, 322247⟩, ⟨2146, 4605569, 322807⟩, ⟨2148, 4613971, 323369⟩,
  ⟨2150, 4622693, 323923⟩, ⟨2152, 4631351, 324491⟩, ⟨2154, 4639867, 325043⟩,
  ⟨2156, 4648349, 325597⟩, ⟨2158, 4657171, 326141⟩, ⟨2160, 4665761, 326701⟩,
  ⟨2162, 4674407, 327277⟩, ⟨2164, 4682959, 327851⟩, ⟨2166, 4691767, 328421⟩,
  ⟨2168, 4700621, 329009⟩, ⟨2170, 4709021, 329551⟩]

def rows30 : List Point := [
  ⟨2172, 4717841, 330131⟩, ⟨2174, 4726279, 330679⟩, ⟨2176, 4734991, 331259⟩,
  ⟨2178, 4743703, 331819⟩, ⟨2180, 4752821, 332393⟩, ⟨2182, 4761269, 332947⟩,
  ⟨2184, 4769867, 333503⟩, ⟨2186, 4778723, 334069⟩, ⟨2188, 4787551, 334637⟩,
  ⟨2190, 4796461, 335207⟩, ⟨2192, 4805443, 335807⟩, ⟨2194, 4813909, 336353⟩,
  ⟨2196, 4822669, 336929⟩, ⟨2198, 4831243, 337457⟩, ⟨2200, 4840943, 338119⟩,
  ⟨2202, 4849381, 338659⟩, ⟨2204, 4857637, 339187⟩, ⟨2206, 4866503, 339769⟩,
  ⟨2208, 4875677, 340369⟩]

def rows31 : List Point := [
  ⟨2210, 4884127, 340919⟩, ⟨2212, 4893079, 341521⟩, ⟨2214, 4901857, 342131⟩,
  ⟨2216, 4910767, 342691⟩, ⟨2218, 4919591, 343253⟩, ⟨2220, 4928471, 343831⟩,
  ⟨2222, 4937441, 344417⟩, ⟨2224, 4946237, 345001⟩, ⟨2226, 4955089, 345571⟩,
  ⟨2228, 4964261, 346169⟩, ⟨2230, 4972909, 346739⟩, ⟨2232, 4981903, 347329⟩,
  ⟨2234, 4990781, 347929⟩, ⟨2236, 5000251, 348527⟩, ⟨2238, 5008859, 349079⟩,
  ⟨2240, 5017613, 349637⟩, ⟨2242, 5026789, 350237⟩, ⟨2244, 5035573, 350809⟩,
  ⟨2246, 5044561, 351383⟩]

def rows32 : List Point := [
  ⟨2248, 5053613, 351959⟩, ⟨2250, 5062543, 352543⟩, ⟨2252, 5071667, 353137⟩,
  ⟨2254, 5080577, 353711⟩, ⟨2256, 5089607, 354301⟩, ⟨2258, 5098573, 354883⟩,
  ⟨2260, 5107759, 355457⟩, ⟨2262, 5116831, 356039⟩, ⟨2264, 5125951, 356647⟩,
  ⟨2266, 5134907, 357229⟩, ⟨2268, 5143837, 357809⟩, ⟨2270, 5153381, 358417⟩,
  ⟨2272, 5162071, 358979⟩, ⟨2274, 5171161, 359561⟩, ⟨2276, 5180677, 360163⟩,
  ⟨2278, 5189797, 360749⟩, ⟨2280, 5198551, 361313⟩, ⟨2282, 5207549, 361919⟩,
  ⟨2284, 5216941, 362521⟩]

def rows33 : List Point := [
  ⟨2286, 5226203, 363119⟩, ⟨2288, 5235073, 363691⟩, ⟨2290, 5244103, 364291⟩,
  ⟨2292, 5253383, 364909⟩, ⟨2294, 5262451, 365479⟩, ⟨2296, 5271883, 366097⟩,
  ⟨2298, 5280883, 366677⟩, ⟨2300, 5290133, 367259⟩, ⟨2302, 5299213, 367853⟩,
  ⟨2304, 5308609, 368471⟩, ⟨2306, 5318063, 369067⟩, ⟨2308, 5326963, 369637⟩,
  ⟨2310, 5336141, 370241⟩, ⟨2312, 5345383, 370837⟩, ⟨2314, 5354953, 371447⟩,
  ⟨2316, 5364091, 372037⟩, ⟨2318, 5373163, 372607⟩, ⟨2320, 5382961, 373273⟩,
  ⟨2322, 5391719, 373837⟩]

def rows34 : List Point := [
  ⟨2324, 5401213, 374441⟩, ⟨2326, 5410393, 375017⟩, ⟨2328, 5419627, 375607⟩,
  ⟨2330, 5429063, 376231⟩, ⟨2332, 5438369, 376837⟩, ⟨2334, 5448127, 377459⟩,
  ⟨2336, 5457091, 378041⟩, ⟨2338, 5466541, 378661⟩, ⟨2340, 5476327, 379273⟩,
  ⟨2342, 5485187, 379837⟩, ⟨2344, 5494549, 380441⟩, ⟨2346, 5503721, 381037⟩,
  ⟨2348, 5513107, 381629⟩, ⟨2350, 5522519, 382229⟩, ⟨2352, 5531927, 382813⟩,
  ⟨2354, 5541533, 383459⟩, ⟨2356, 5550739, 384029⟩, ⟨2358, 5560351, 384641⟩]

def rows35 : List Point := [
  ⟨2360, 5569609, 385249⟩, ⟨2362, 5579129, 385837⟩, ⟨2364, 5588663, 386471⟩,
  ⟨2366, 5598077, 387071⟩, ⟨2368, 5607601, 387677⟩, ⟨2370, 5616907, 388277⟩,
  ⟨2372, 5626441, 388879⟩, ⟨2374, 5635999, 389507⟩, ⟨2376, 5645483, 390097⟩,
  ⟨2378, 5655019, 390703⟩, ⟨2380, 5664817, 391331⟩, ⟨2382, 5673929, 391907⟩,
  ⟨2384, 5683619, 392519⟩, ⟨2386, 5693117, 393143⟩, ⟨2388, 5702623, 393779⟩,
  ⟨2390, 5712359, 394393⟩, ⟨2392, 5721803, 395023⟩, ⟨2394, 5731291, 395627⟩]

def rows36 : List Point := [
  ⟨2396, 5740979, 396239⟩, ⟨2398, 5750809, 396871⟩, ⟨2400, 5760109, 397469⟩,
  ⟨2402, 5769677, 398059⟩, ⟨2404, 5779399, 398681⟩, ⟨2406, 5788837, 399277⟩,
  ⟨2408, 5798467, 399899⟩, ⟨2410, 5808617, 400559⟩, ⟨2412, 5818193, 401161⟩,
  ⟨2414, 5827417, 401743⟩, ⟨2416, 5837201, 402371⟩, ⟨2418, 5846821, 402991⟩,
  ⟨2420, 5856443, 403621⟩, ⟨2422, 5866607, 404249⟩, ⟨2424, 5875813, 404843⟩,
  ⟨2426, 5885531, 405497⟩, ⟨2428, 5895793, 406169⟩, ⟨2430, 5905499, 406789⟩]

def rows37 : List Point := [
  ⟨2432, 5914801, 407401⟩, ⟨2434, 5924531, 408041⟩, ⟨2436, 5934317, 408677⟩,
  ⟨2438, 5944369, 409327⟩, ⟨2440, 5953679, 409909⟩, ⟨2442, 5963729, 410551⟩,
  ⟨2444, 5973287, 411143⟩, ⟨2446, 5983277, 411779⟩, ⟨2448, 5992747, 412397⟩,
  ⟨2450, 6002509, 413009⟩, ⟨2452, 6012673, 413681⟩, ⟨2454, 6022127, 414283⟩,
  ⟨2456, 6032111, 414949⟩, ⟨2458, 6041977, 415543⟩, ⟨2460, 6051611, 416159⟩,
  ⟨2462, 6061519, 416797⟩, ⟨2464, 6071479, 417419⟩]

def rows38 : List Point := [
  ⟨2466, 6081233, 418051⟩, ⟨2468, 6091541, 418699⟩, ⟨2470, 6100987, 419317⟩,
  ⟨2472, 6110933, 419953⟩, ⟨2474, 6120889, 420593⟩, ⟨2476, 6131119, 421241⟩,
  ⟨2478, 6140539, 421847⟩, ⟨2480, 6151267, 422537⟩, ⟨2482, 6160393, 423121⟩,
  ⟨2484, 6170363, 423769⟩, ⟨2486, 6180233, 424397⟩, ⟨2488, 6190411, 425027⟩,
  ⟨2490, 6200371, 425681⟩, ⟨2492, 6210203, 426301⟩, ⟨2494, 6220237, 426913⟩,
  ⟨2496, 6230617, 427579⟩, ⟨2498, 6240527, 428221⟩]

def rows39 : List Point := [
  ⟨2500, 6250261, 428833⟩, ⟨2502, 6260017, 429467⟩, ⟨2504, 6270073, 430121⟩,
  ⟨2506, 6280283, 430769⟩, ⟨2508, 6290149, 431423⟩, ⟨2510, 6300313, 432097⟩,
  ⟨2512, 6310243, 432737⟩, ⟨2514, 6320219, 433369⟩, ⟨2516, 6330319, 434029⟩,
  ⟨2518, 6340409, 434659⟩, ⟨2520, 6350563, 435307⟩, ⟨2522, 6360647, 435947⟩,
  ⟨2524, 6370739, 436571⟩, ⟨2526, 6380849, 437191⟩, ⟨2528, 6390887, 437819⟩,
  ⟨2530, 6401029, 438467⟩, ⟨2532, 6411149, 439123⟩]

def rows40 : List Point := [
  ⟨2534, 6421237, 439759⟩, ⟨2536, 6431387, 440399⟩, ⟨2538, 6441473, 441029⟩,
  ⟨2540, 6451871, 441697⟩, ⟨2542, 6462199, 442363⟩, ⟨2544, 6471977, 442979⟩,
  ⟨2546, 6482233, 443629⟩, ⟨2548, 6492329, 444271⟩, ⟨2550, 6502501, 444929⟩,
  ⟨2552, 6512711, 445583⟩, ⟨2554, 6522931, 446227⟩, ⟨2556, 6533239, 446891⟩,
  ⟨2558, 6543499, 447541⟩, ⟨2560, 6553777, 448187⟩, ⟨2562, 6563981, 448853⟩,
  ⟨2564, 6574889, 449543⟩, ⟨2566, 6584713, 450193⟩]

def rows41 : List Point := [
  ⟨2568, 6594821, 450829⟩, ⟨2570, 6605033, 451481⟩, ⟨2572, 6615353, 452159⟩,
  ⟨2574, 6625571, 452797⟩, ⟨2576, 6635963, 453451⟩, ⟨2578, 6646313, 454109⟩,
  ⟨2580, 6656759, 454759⟩, ⟨2582, 6666883, 455393⟩, ⟨2584, 6677171, 456047⟩,
  ⟨2586, 6687617, 456697⟩, ⟨2588, 6697837, 457363⟩, ⟨2590, 6708179, 458027⟩,
  ⟨2592, 6718487, 458701⟩, ⟨2594, 6729061, 459373⟩, ⟨2596, 6739477, 460039⟩,
  ⟨2598, 6749803, 460697⟩]

def rows42 : List Point := [
  ⟨2600, 6760147, 461381⟩, ⟨2602, 6770839, 462041⟩, ⟨2604, 6780863, 462673⟩,
  ⟨2606, 6791311, 463313⟩, ⟨2608, 6801727, 463973⟩, ⟨2610, 6812353, 464663⟩,
  ⟨2612, 6822713, 465331⟩, ⟨2614, 6833059, 465989⟩, ⟨2616, 6843799, 466673⟩,
  ⟨2618, 6853967, 467317⟩, ⟨2620, 6864449, 468019⟩, ⟨2622, 6874913, 468683⟩,
  ⟨2624, 6885407, 469363⟩, ⟨2626, 6895951, 470039⟩, ⟨2628, 6906469, 470689⟩,
  ⟨2630, 6917093, 471353⟩]

def rows43 : List Point := [
  ⟨2632, 6927559, 472019⟩, ⟨2634, 6937967, 472697⟩, ⟨2636, 6948523, 473377⟩,
  ⟨2638, 6959123, 474049⟩, ⟨2640, 6969817, 474737⟩, ⟨2642, 6980317, 475403⟩,
  ⟨2644, 6990751, 476059⟩, ⟨2646, 7001431, 476737⟩, ⟨2648, 7012261, 477409⟩,
  ⟨2650, 7022507, 478067⟩, ⟨2652, 7033199, 478763⟩, ⟨2654, 7043887, 479461⟩,
  ⟨2656, 7054493, 480143⟩, ⟨2658, 7065239, 480803⟩, ⟨2660, 7075763, 481469⟩,
  ⟨2662, 7086881, 482179⟩]

def rows44 : List Point := [
  ⟨2664, 7096907, 482819⟩, ⟨2666, 7107593, 483523⟩, ⟨2668, 7118231, 484193⟩,
  ⟨2670, 7129159, 484853⟩, ⟨2672, 7139659, 485497⟩, ⟨2674, 7150459, 486193⟩,
  ⟨2676, 7161103, 486869⟩, ⟨2678, 7171849, 487561⟩, ⟨2680, 7182451, 488209⟩,
  ⟨2682, 7193257, 488893⟩, ⟨2684, 7203881, 489571⟩, ⟨2686, 7214633, 490247⟩,
  ⟨2688, 7225349, 490927⟩, ⟨2690, 7236331, 491611⟩, ⟨2692, 7246951, 492293⟩,
  ⟨2694, 7257821, 492979⟩]

def rows45 : List Point := [
  ⟨2696, 7268971, 493693⟩, ⟨2698, 7279253, 494353⟩, ⟨2700, 7290043, 495037⟩,
  ⟨2702, 7301401, 495749⟩, ⟨2704, 7311809, 496399⟩, ⟨2706, 7322663, 497093⟩,
  ⟨2708, 7333397, 497771⟩, ⟨2710, 7344409, 498439⟩, ⟨2712, 7355149, 499127⟩,
  ⟨2714, 7366033, 499819⟩, ⟨2716, 7376851, 500519⟩, ⟨2718, 7387543, 501187⟩,
  ⟨2720, 7398403, 501863⟩, ⟨2722, 7409359, 502543⟩, ⟨2724, 7420337, 503249⟩,
  ⟨2726, 7431097, 503929⟩]

def rows46 : List Point := [
  ⟨2728, 7442153, 504631⟩, ⟨2730, 7453009, 505339⟩, ⟨2732, 7464749, 506047⟩,
  ⟨2734, 7474967, 506683⟩, ⟨2736, 7485757, 507383⟩, ⟨2738, 7497059, 508073⟩,
  ⟨2740, 7508147, 508771⟩, ⟨2742, 7518727, 509441⟩, ⟨2744, 7529713, 510101⟩,
  ⟨2746, 7540567, 510803⟩, ⟨2748, 7551527, 511519⟩, ⟨2750, 7563013, 512249⟩,
  ⟨2752, 7573519, 512891⟩, ⟨2754, 7584937, 513593⟩, ⟨2756, 7595657, 514289⟩]

def rows47 : List Point := [
  ⟨2758, 7607209, 515041⟩, ⟨2760, 7617809, 515701⟩, ⟨2762, 7628659, 516407⟩,
  ⟨2764, 7639699, 517081⟩, ⟨2766, 7651277, 517817⟩, ⟨2768, 7662103, 518509⟩,
  ⟨2770, 7672927, 519193⟩, ⟨2772, 7684009, 519881⟩, ⟨2774, 7695293, 520607⟩,
  ⟨2776, 7706393, 521299⟩, ⟨2778, 7717313, 521993⟩, ⟨2780, 7728533, 522703⟩,
  ⟨2782, 7739687, 523387⟩, ⟨2784, 7750741, 524071⟩, ⟨2786, 7762133, 524789⟩]

def rows48 : List Point := [
  ⟨2788, 7772977, 525467⟩, ⟨2790, 7784459, 526189⟩, ⟨2792, 7795331, 526853⟩,
  ⟨2794, 7806619, 527581⟩, ⟨2796, 7817749, 528289⟩, ⟨2798, 7828853, 528973⟩,
  ⟨2800, 7840037, 529691⟩, ⟨2802, 7851457, 530429⟩, ⟨2804, 7862557, 531133⟩,
  ⟨2806, 7873651, 531833⟩, ⟨2808, 7884967, 532561⟩, ⟨2810, 7896139, 533263⟩,
  ⟨2812, 7907429, 533959⟩, ⟨2814, 7918643, 534671⟩, ⟨2816, 7930031, 535387⟩]

def rows49 : List Point := [
  ⟨2818, 7941229, 536087⟩, ⟨2820, 7952419, 536801⟩, ⟨2822, 7964129, 537527⟩,
  ⟨2824, 7975531, 538247⟩, ⟨2826, 7986371, 538939⟩, ⟨2828, 7997623, 539639⟩,
  ⟨2830, 8008933, 540347⟩, ⟨2832, 8020429, 541049⟩, ⟨2834, 8031763, 541759⟩,
  ⟨2836, 8043017, 542461⟩, ⟨2838, 8054507, 543187⟩, ⟨2840, 8065627, 543911⟩,
  ⟨2842, 8077001, 544613⟩, ⟨2844, 8088569, 545329⟩, ⟨2846, 8099879, 546017⟩]

def rows50 : List Point := [
  ⟨2848, 8111263, 546719⟩, ⟨2850, 8122603, 547441⟩, ⟨2852, 8134363, 548189⟩,
  ⟨2854, 8145419, 548869⟩, ⟨2856, 8157001, 549607⟩, ⟨2858, 8168549, 550337⟩,
  ⟨2860, 8179621, 551027⟩, ⟨2862, 8191181, 551767⟩, ⟨2864, 8202659, 552481⟩,
  ⟨2866, 8214223, 553229⟩, ⟨2868, 8225431, 553919⟩, ⟨2870, 8237029, 554663⟩,
  ⟨2872, 8248391, 555383⟩, ⟨2874, 8260051, 556103⟩, ⟨2876, 8271533, 556811⟩]

def rows51 : List Point := [
  ⟨2878, 8282887, 557533⟩, ⟨2880, 8294411, 558251⟩, ⟨2882, 8306153, 558997⟩,
  ⟨2884, 8317457, 559703⟩, ⟨2886, 8329093, 560437⟩, ⟨2888, 8340841, 561161⟩,
  ⟨2890, 8352173, 561907⟩, ⟨2892, 8363807, 562607⟩, ⟨2894, 8375347, 563327⟩,
  ⟨2896, 8386817, 564059⟩, ⟨2898, 8398633, 564793⟩, ⟨2900, 8410153, 565507⟩,
  ⟨2902, 8421653, 566231⟩, ⟨2904, 8433463, 566963⟩, ⟨2906, 8444941, 567653⟩]

def rows52 : List Point := [
  ⟨2908, 8456551, 568387⟩, ⟨2910, 8468323, 569111⟩, ⟨2912, 8479817, 569839⟩,
  ⟨2914, 8491429, 570587⟩, ⟨2916, 8503093, 571321⟩, ⟨2918, 8514749, 572063⟩,
  ⟨2920, 8526451, 572813⟩, ⟨2922, 8538457, 573557⟩, ⟨2924, 8550037, 574279⟩,
  ⟨2926, 8561803, 575027⟩, ⟨2928, 8573221, 575747⟩, ⟨2930, 8584987, 576509⟩,
  ⟨2932, 8596901, 577249⟩, ⟨2934, 8608571, 577979⟩]

def rows53 : List Point := [
  ⟨2936, 8620187, 578719⟩, ⟨2938, 8632123, 579451⟩, ⟨2940, 8643647, 580183⟩,
  ⟨2942, 8655457, 580927⟩, ⟨2944, 8667137, 581657⟩, ⟨2946, 8679071, 582391⟩,
  ⟨2948, 8690917, 583139⟩, ⟨2950, 8702543, 583879⟩, ⟨2952, 8714339, 584627⟩,
  ⟨2954, 8726273, 585383⟩, ⟨2956, 8737979, 586111⟩, ⟨2958, 8749771, 586837⟩,
  ⟨2960, 8761703, 587599⟩, ⟨2962, 8773469, 588347⟩]

def rows54 : List Point := [
  ⟨2964, 8785303, 589109⟩, ⟨2966, 8797441, 589847⟩, ⟨2968, 8809117, 590567⟩,
  ⟨2970, 8821009, 591301⟩, ⟨2972, 8832893, 592057⟩, ⟨2974, 8845069, 592793⟩,
  ⟨2976, 8856763, 593531⟩, ⟨2978, 8868529, 594241⟩, ⟨2980, 8880491, 595003⟩,
  ⟨2982, 8892391, 595733⟩, ⟨2984, 8904631, 596489⟩, ⟨2986, 8916379, 597239⟩,
  ⟨2988, 8928253, 598007⟩, ⟨2990, 8940479, 598777⟩]

def rows55 : List Point := [
  ⟨2992, 8952311, 599513⟩, ⟨2994, 8964079, 600217⟩, ⟨2996, 8976047, 600959⟩,
  ⟨2998, 8988281, 601747⟩, ⟨3000, 9000209, 602501⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem allCovered : Covered ⟨3000, 9000209, 602501⟩ := by
  have block0 : Covered ⟨126, 15973, 1861⟩ :=
    window_sound ⟨0, 0, 0⟩ ⟨126, 15973, 1861⟩ rows0 (by decide) (by decide)
      (by decide +kernel) base
  have block1 : Covered ⟨254, 64679, 6469⟩ :=
    window_sound ⟨126, 15973, 1861⟩ ⟨254, 64679, 6469⟩ rows1 (by decide) (by decide)
      (by decide +kernel) block0
  have block2 : Covered ⟨382, 146051, 13513⟩ :=
    window_sound ⟨254, 64679, 6469⟩ ⟨382, 146051, 13513⟩ rows2 (by decide) (by decide)
      (by decide +kernel) block1
  have block3 : Covered ⟨510, 260207, 22853⟩ :=
    window_sound ⟨382, 146051, 13513⟩ ⟨510, 260207, 22853⟩ rows3 (by decide) (by decide)
      (by decide +kernel) block2
  have block4 : Covered ⟨638, 407177, 34381⟩ :=
    window_sound ⟨510, 260207, 22853⟩ ⟨638, 407177, 34381⟩ rows4 (by decide) (by decide)
      (by decide +kernel) block3
  have block5 : Covered ⟨762, 580733, 47639⟩ :=
    window_sound ⟨638, 407177, 34381⟩ ⟨762, 580733, 47639⟩ rows5 (by decide) (by decide)
      (by decide +kernel) block4
  have block6 : Covered ⟨868, 753439, 60493⟩ :=
    window_sound ⟨762, 580733, 47639⟩ ⟨868, 753439, 60493⟩ rows6 (by decide) (by decide)
      (by decide +kernel) block5
  have block7 : Covered ⟨962, 925937, 73181⟩ :=
    window_sound ⟨868, 753439, 60493⟩ ⟨962, 925937, 73181⟩ rows7 (by decide) (by decide)
      (by decide +kernel) block6
  have block8 : Covered ⟨1048, 1098373, 85601⟩ :=
    window_sound ⟨962, 925937, 73181⟩ ⟨1048, 1098373, 85601⟩ rows8 (by decide) (by decide)
      (by decide +kernel) block7
  have block9 : Covered ⟨1128, 1272653, 98101⟩ :=
    window_sound ⟨1048, 1098373, 85601⟩ ⟨1128, 1272653, 98101⟩ rows9 (by decide) (by decide)
      (by decide +kernel) block8
  have block10 : Covered ⟨1202, 1444873, 110261⟩ :=
    window_sound ⟨1128, 1272653, 98101⟩ ⟨1202, 1444873, 110261⟩ rows10 (by decide) (by decide)
      (by decide +kernel) block9
  have block11 : Covered ⟨1272, 1618049, 122399⟩ :=
    window_sound ⟨1202, 1444873, 110261⟩ ⟨1272, 1618049, 122399⟩ rows11 (by decide) (by decide)
      (by decide +kernel) block10
  have block12 : Covered ⟨1338, 1790539, 134399⟩ :=
    window_sound ⟨1272, 1618049, 122399⟩ ⟨1338, 1790539, 134399⟩ rows12 (by decide) (by decide)
      (by decide +kernel) block11
  have block13 : Covered ⟨1400, 1960061, 146191⟩ :=
    window_sound ⟨1338, 1790539, 134399⟩ ⟨1400, 1960061, 146191⟩ rows13 (by decide) (by decide)
      (by decide +kernel) block12
  have block14 : Covered ⟨1460, 2131669, 157991⟩ :=
    window_sound ⟨1400, 1960061, 146191⟩ ⟨1460, 2131669, 157991⟩ rows14 (by decide) (by decide)
      (by decide +kernel) block13
  have block15 : Covered ⟨1518, 2304349, 169817⟩ :=
    window_sound ⟨1460, 2131669, 157991⟩ ⟨1518, 2304349, 169817⟩ rows15 (by decide) (by decide)
      (by decide +kernel) block14
  have block16 : Covered ⟨1574, 2477611, 181549⟩ :=
    window_sound ⟨1518, 2304349, 169817⟩ ⟨1574, 2477611, 181549⟩ rows16 (by decide) (by decide)
      (by decide +kernel) block15
  have block17 : Covered ⟨1628, 2650603, 193301⟩ :=
    window_sound ⟨1574, 2477611, 181549⟩ ⟨1628, 2650603, 193301⟩ rows17 (by decide) (by decide)
      (by decide +kernel) block16
  have block18 : Covered ⟨1680, 2822423, 204917⟩ :=
    window_sound ⟨1628, 2650603, 193301⟩ ⟨1680, 2822423, 204917⟩ rows18 (by decide) (by decide)
      (by decide +kernel) block17
  have block19 : Covered ⟨1730, 2993131, 216347⟩ :=
    window_sound ⟨1680, 2822423, 204917⟩ ⟨1730, 2993131, 216347⟩ rows19 (by decide) (by decide)
      (by decide +kernel) block18
  have block20 : Covered ⟨1778, 3161309, 227597⟩ :=
    window_sound ⟨1730, 2993131, 216347⟩ ⟨1778, 3161309, 227597⟩ rows20 (by decide) (by decide)
      (by decide +kernel) block19
  have block21 : Covered ⟨1826, 3334673, 239201⟩ :=
    window_sound ⟨1778, 3161309, 227597⟩ ⟨1826, 3334673, 239201⟩ rows21 (by decide) (by decide)
      (by decide +kernel) block20
  have block22 : Covered ⟨1872, 3504437, 250441⟩ :=
    window_sound ⟨1826, 3334673, 239201⟩ ⟨1872, 3504437, 250441⟩ rows22 (by decide) (by decide)
      (by decide +kernel) block21
  have block23 : Covered ⟨1918, 3678791, 261983⟩ :=
    window_sound ⟨1872, 3504437, 250441⟩ ⟨1918, 3678791, 261983⟩ rows23 (by decide) (by decide)
      (by decide +kernel) block22
  have block24 : Covered ⟨1962, 3849479, 273289⟩ :=
    window_sound ⟨1918, 3678791, 261983⟩ ⟨1962, 3849479, 273289⟩ rows24 (by decide) (by decide)
      (by decide +kernel) block23
  have block25 : Covered ⟨2006, 4024037, 284741⟩ :=
    window_sound ⟨1962, 3849479, 273289⟩ ⟨2006, 4024037, 284741⟩ rows25 (by decide) (by decide)
      (by decide +kernel) block24
  have block26 : Covered ⟨2048, 4194329, 295949⟩ :=
    window_sound ⟨2006, 4024037, 284741⟩ ⟨2048, 4194329, 295949⟩ rows26 (by decide) (by decide)
      (by decide +kernel) block25
  have block27 : Covered ⟨2090, 4368151, 307253⟩ :=
    window_sound ⟨2048, 4194329, 295949⟩ ⟨2090, 4368151, 307253⟩ rows27 (by decide) (by decide)
      (by decide +kernel) block26
  have block28 : Covered ⟨2130, 4536929, 318323⟩ :=
    window_sound ⟨2090, 4368151, 307253⟩ ⟨2130, 4536929, 318323⟩ rows28 (by decide) (by decide)
      (by decide +kernel) block27
  have block29 : Covered ⟨2170, 4709021, 329551⟩ :=
    window_sound ⟨2130, 4536929, 318323⟩ ⟨2170, 4709021, 329551⟩ rows29 (by decide) (by decide)
      (by decide +kernel) block28
  have block30 : Covered ⟨2208, 4875677, 340369⟩ :=
    window_sound ⟨2170, 4709021, 329551⟩ ⟨2208, 4875677, 340369⟩ rows30 (by decide) (by decide)
      (by decide +kernel) block29
  have block31 : Covered ⟨2246, 5044561, 351383⟩ :=
    window_sound ⟨2208, 4875677, 340369⟩ ⟨2246, 5044561, 351383⟩ rows31 (by decide) (by decide)
      (by decide +kernel) block30
  have block32 : Covered ⟨2284, 5216941, 362521⟩ :=
    window_sound ⟨2246, 5044561, 351383⟩ ⟨2284, 5216941, 362521⟩ rows32 (by decide) (by decide)
      (by decide +kernel) block31
  have block33 : Covered ⟨2322, 5391719, 373837⟩ :=
    window_sound ⟨2284, 5216941, 362521⟩ ⟨2322, 5391719, 373837⟩ rows33 (by decide) (by decide)
      (by decide +kernel) block32
  have block34 : Covered ⟨2358, 5560351, 384641⟩ :=
    window_sound ⟨2322, 5391719, 373837⟩ ⟨2358, 5560351, 384641⟩ rows34 (by decide) (by decide)
      (by decide +kernel) block33
  have block35 : Covered ⟨2394, 5731291, 395627⟩ :=
    window_sound ⟨2358, 5560351, 384641⟩ ⟨2394, 5731291, 395627⟩ rows35 (by decide) (by decide)
      (by decide +kernel) block34
  have block36 : Covered ⟨2430, 5905499, 406789⟩ :=
    window_sound ⟨2394, 5731291, 395627⟩ ⟨2430, 5905499, 406789⟩ rows36 (by decide) (by decide)
      (by decide +kernel) block35
  have block37 : Covered ⟨2464, 6071479, 417419⟩ :=
    window_sound ⟨2430, 5905499, 406789⟩ ⟨2464, 6071479, 417419⟩ rows37 (by decide) (by decide)
      (by decide +kernel) block36
  have block38 : Covered ⟨2498, 6240527, 428221⟩ :=
    window_sound ⟨2464, 6071479, 417419⟩ ⟨2498, 6240527, 428221⟩ rows38 (by decide) (by decide)
      (by decide +kernel) block37
  have block39 : Covered ⟨2532, 6411149, 439123⟩ :=
    window_sound ⟨2498, 6240527, 428221⟩ ⟨2532, 6411149, 439123⟩ rows39 (by decide) (by decide)
      (by decide +kernel) block38
  have block40 : Covered ⟨2566, 6584713, 450193⟩ :=
    window_sound ⟨2532, 6411149, 439123⟩ ⟨2566, 6584713, 450193⟩ rows40 (by decide) (by decide)
      (by decide +kernel) block39
  have block41 : Covered ⟨2598, 6749803, 460697⟩ :=
    window_sound ⟨2566, 6584713, 450193⟩ ⟨2598, 6749803, 460697⟩ rows41 (by decide) (by decide)
      (by decide +kernel) block40
  have block42 : Covered ⟨2630, 6917093, 471353⟩ :=
    window_sound ⟨2598, 6749803, 460697⟩ ⟨2630, 6917093, 471353⟩ rows42 (by decide) (by decide)
      (by decide +kernel) block41
  have block43 : Covered ⟨2662, 7086881, 482179⟩ :=
    window_sound ⟨2630, 6917093, 471353⟩ ⟨2662, 7086881, 482179⟩ rows43 (by decide) (by decide)
      (by decide +kernel) block42
  have block44 : Covered ⟨2694, 7257821, 492979⟩ :=
    window_sound ⟨2662, 7086881, 482179⟩ ⟨2694, 7257821, 492979⟩ rows44 (by decide) (by decide)
      (by decide +kernel) block43
  have block45 : Covered ⟨2726, 7431097, 503929⟩ :=
    window_sound ⟨2694, 7257821, 492979⟩ ⟨2726, 7431097, 503929⟩ rows45 (by decide) (by decide)
      (by decide +kernel) block44
  have block46 : Covered ⟨2756, 7595657, 514289⟩ :=
    window_sound ⟨2726, 7431097, 503929⟩ ⟨2756, 7595657, 514289⟩ rows46 (by decide) (by decide)
      (by decide +kernel) block45
  have block47 : Covered ⟨2786, 7762133, 524789⟩ :=
    window_sound ⟨2756, 7595657, 514289⟩ ⟨2786, 7762133, 524789⟩ rows47 (by decide) (by decide)
      (by decide +kernel) block46
  have block48 : Covered ⟨2816, 7930031, 535387⟩ :=
    window_sound ⟨2786, 7762133, 524789⟩ ⟨2816, 7930031, 535387⟩ rows48 (by decide) (by decide)
      (by decide +kernel) block47
  have block49 : Covered ⟨2846, 8099879, 546017⟩ :=
    window_sound ⟨2816, 7930031, 535387⟩ ⟨2846, 8099879, 546017⟩ rows49 (by decide) (by decide)
      (by decide +kernel) block48
  have block50 : Covered ⟨2876, 8271533, 556811⟩ :=
    window_sound ⟨2846, 8099879, 546017⟩ ⟨2876, 8271533, 556811⟩ rows50 (by decide) (by decide)
      (by decide +kernel) block49
  have block51 : Covered ⟨2906, 8444941, 567653⟩ :=
    window_sound ⟨2876, 8271533, 556811⟩ ⟨2906, 8444941, 567653⟩ rows51 (by decide) (by decide)
      (by decide +kernel) block50
  have block52 : Covered ⟨2934, 8608571, 577979⟩ :=
    window_sound ⟨2906, 8444941, 567653⟩ ⟨2934, 8608571, 577979⟩ rows52 (by decide) (by decide)
      (by decide +kernel) block51
  have block53 : Covered ⟨2962, 8773469, 588347⟩ :=
    window_sound ⟨2934, 8608571, 577979⟩ ⟨2962, 8773469, 588347⟩ rows53 (by decide) (by decide)
      (by decide +kernel) block52
  have block54 : Covered ⟨2990, 8940479, 598777⟩ :=
    window_sound ⟨2962, 8773469, 588347⟩ ⟨2990, 8940479, 598777⟩ rows54 (by decide) (by decide)
      (by decide +kernel) block53
  have block55 : Covered ⟨3000, 9000209, 602501⟩ :=
    window_sound ⟨2990, 8940479, 598777⟩ ⟨3000, 9000209, 602501⟩ rows55 (by decide) (by decide)
      (by decide +kernel) block54
  exact block55

end A263206Certificate

theorem OMA.solution : OMA.R_oeis_a263206_R1.H1 := A263206Certificate.allCovered.2
