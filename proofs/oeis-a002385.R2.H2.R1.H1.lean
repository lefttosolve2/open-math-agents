import OMAReductions.R_oeis_a002385_R2_H2_R1

/-!
# The seven-digit prime-index test in A002385

Ivan N. Ianakiev reports testing the first eight million palindromic prime indices
in https://oeis.org/A002385 . This verifies the seven-digit/five-digit case of
the public reduction. The segmented sieve adapts Dmitry Golubev's A357741
certificate (crediting Neal Patel and Daniel Zagaynov), and the bit counts
adapt @irreg's A366274 formalization:
https://github.com/lefttosolve2/open-math-agents/pull/220861 and
https://github.com/lefttosolve2/open-math-agents/blob/c0f0f1b365cebb115d11f240f6aca0b7cbae8a65/proofs/oeis-a366274.R1.H2.R1.H2.R1.H2.lean .
-/

/-! The segmented prime sieve below comes from the A357741 endpoint proof (OMA #220861),
via the A263001/A262999 formalizations and Neal Patel’s A262995Refutation.

MIT License

Copyright (c) 2026 Neal Patel

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace OMA.PalPrimeSeven.Sieve

/-! ## Bitmask of the multiples of `d` -/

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

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

end OMA.PalPrimeSeven.Sieve

namespace OMA.PalPrimeSeven.Pop
def gs (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * gs p k

/-- fast closed form of `gs` -/
def gsF (p k : ℕ) : ℕ := (2 ^ (p * k) - 1) / (2 ^ p - 1)

lemma gs_mul (p k : ℕ) : gs p k * (2 ^ p - 1) + 1 = 2 ^ (p * k) := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  induction k with
  | zero => simp [gs]
  | succ k ih =>
    simp only [gs]
    rw [Nat.mul_succ, pow_add, ← ih]
    zify [h1]
    ring

lemma gsF_eq {p : ℕ} (hp : 0 < p) (k : ℕ) : gsF p k = gs p k := by
  have h2 : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  unfold gsF
  rw [← gs_mul p k, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

def laneSum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + laneSum w n (x / 2 ^ w)

def mskR (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 ^ w - 1) + 2 ^ (2 * w) * mskR w n

lemma mskR_eq {w : ℕ} (hw : 0 < w) (n : ℕ) : gsF (2 * w) n * (2 ^ w - 1) = mskR w n := by
  rw [gsF_eq (by omega)]
  induction n with
  | zero => simp [gs, mskR]
  | succ n ih => simp only [gs, mskR, ← ih]; ring

def stepS (w n x : ℕ) : ℕ :=
  (x &&& (gsF (2 * w) n * (2 ^ w - 1))) + ((x >>> w) &&& (gsF (2 * w) n * (2 ^ w - 1)))

lemma land_mskR (w n x : ℕ) :
    x &&& mskR w (n + 1) = x % 2 ^ w + 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& mskR w n) := by
  have hw1 : 2 ^ w - 1 < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_two_pow (n := w); omega
  have hw2 : x % 2 ^ w < 2 ^ (2 * w) := by
    have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mod_lt x (Nat.two_pow_pos w); omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, mskR, add_comm (2 ^ w - 1), Nat.testBit_two_pow_mul_add _ hw1,
    add_comm (x % 2 ^ w), Nat.testBit_two_pow_mul_add _ hw2]
  split_ifs with h
  · simp [Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

lemma laneSum_step {w : ℕ} (hw : 0 < w) (n x : ℕ) :
    laneSum (2 * w) n (stepS w n x) = laneSum w (2 * n) x := by
  unfold stepS
  rw [mskR_eq hw]
  induction n generalizing x with
  | zero => simp [laneSum]
  | succ n ih =>
    simp only [Nat.shiftRight_eq_div_pow] at ih ⊢
    rw [land_mskR, land_mskR]
    have e1 : x / 2 ^ w / 2 ^ (2 * w) = x / 2 ^ (2 * w) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [e1]
    have hlo : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have h1 := Nat.mod_lt x (Nat.two_pow_pos w)
      have h2 := Nat.mod_lt (x / 2 ^ w) (Nat.two_pow_pos w)
      have h3 : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      nlinarith
    have e2 : x % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) &&& mskR w n) +
        (x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) =
        (x % 2 ^ w + x / 2 ^ w % 2 ^ w) + 2 ^ (2 * w) *
          ((x / 2 ^ (2 * w) &&& mskR w n) + (x / 2 ^ (2 * w) / 2 ^ w &&& mskR w n)) := by ring
    rw [e2]
    simp only [laneSum]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, zero_add]
    rw [ih (x / 2 ^ (2 * w)), show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [laneSum]
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← two_mul]
    ring

def popL : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, w, x => popL k (2 * w) (stepS w (2 ^ k) x)

lemma laneSum_popL (k : ℕ) : ∀ {w : ℕ}, 0 < w → ∀ x,
    laneSum (w * 2 ^ k) 1 (popL k w x) = laneSum w (2 ^ k) x := by
  induction k with
  | zero => intro w _ x; simp [popL]
  | succ k ih =>
    intro w hw x
    simp only [popL]
    rw [show w * 2 ^ (k + 1) = (2 * w) * 2 ^ k by ring, ih (by omega), laneSum_step hw,
      pow_succ, mul_comm]

lemma laneSum_one_count (n : ℕ) : ∀ x, laneSum 1 n x = Nat.count (fun i => x.testBit i = true) n := by
  induction n with
  | zero => intro x; simp [laneSum]
  | succ n ih =>
    intro x
    rw [laneSum, ih, Nat.count_succ']
    simp only [pow_one, Nat.testBit_div_two, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    all_goals simp [h]
    all_goals omega

/-- popcount of the low `2 ^ d` bits -/
def pcnt (d y : ℕ) : ℕ := popL d 1 y % 2 ^ (2 ^ d)

lemma pcnt_eq (d y : ℕ) : pcnt d y = Nat.count (fun i => y.testBit i = true) (2 ^ d) := by
  have h := laneSum_popL d (w := 1) one_pos y
  rw [one_mul] at h
  rw [← laneSum_one_count, ← h]
  simp [laneSum, pcnt]

lemma count_mod_two_pow {k n : ℕ} (hk : k ≤ n) (y : ℕ) :
    Nat.count (fun i => (y % 2 ^ k).testBit i = true) n = Nat.count (fun i => y.testBit i = true) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.count_add]
  have h0 : Nat.count (fun j => (y % 2 ^ k).testBit (k + j) = true) m = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; simp [Nat.testBit_mod_two_pow]
  rw [h0, add_zero]
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]



end OMA.PalPrimeSeven.Pop

namespace OMA.PalPrimeSeven
open Sieve Pop

def strikes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129]

def starts (j : ℕ) := ([0, 3512, 6542, 9439, 12251, 14999, 17704, 20379, 23000, 25607, 28223, 30789, 33335, 35851, 38368, 40883, 43390, 45858, 48340, 50805, 53228, 55672, 58096, 60509, 62946, 65348, 67763, 70169, 72547, 74928, 77279, 79667, 82025, 84379, 86756, 89082, 91465, 93794, 96113, 98460, 100786] : List ℕ).getD j 0

private theorem strikes_spec : strikes = (List.range 1150).filter Nat.Prime := by decide +kernel

def page (j : ℕ) := sieveW (32768*j) 32768 strikes

theorem page_spec {j i : ℕ} (hj : j < 40) (hi : i < 32768) :
    (page j).testBit i = true ↔ (32768*j+i).Prime := by
  have hm {p : ℕ} : p ∈ strikes ↔ p < 1150 ∧ p.Prime := by
    rw [strikes_spec, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [page, testBit_sieveW hi _ (fun d hd => (hm.mp hd).2.pos)]
  apply sieve_cond_iff_prime (N := 1310720) (by omega)
  · intro p hp hs
    exact hm.mpr ⟨by nlinarith, hp⟩
  · exact fun d hd => (hm.mp hd).2.two_le


end OMA.PalPrimeSeven

namespace OMA.PalPrimeSeven
open Sieve Pop
def blockCount (j u : ℕ) := pcnt 15 (page j % 2^u)

theorem blockCount_spec {j u : ℕ} (hj : j < 40) (hu : u ≤ 32768) :
    blockCount j u = Nat.count (fun i => (32768*j+i).Prime) u := by
  rw [blockCount, pcnt_eq, count_mod_two_pow (by simpa using hu)]
  exact count_congr_lt fun i hi => page_spec hj (by omega)

private theorem starts_step : ∀ j : Fin 40,
    starts (j.val+1) = starts j.val + blockCount j.val 32768 := by decide +kernel

theorem starts_spec (j : ℕ) (hj : j ≤ 40) : starts j = Nat.count Nat.Prime (32768*j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h : j < 40 := by omega
    rw [starts_step ⟨j,h⟩, ih (by omega), blockCount_spec h le_rfl,
      Nat.mul_succ, Nat.count_add]

def rank (n : ℕ) := starts (n/32768) + blockCount (n/32768) (n%32768+1)

theorem rank_spec (n : ℕ) (hn : n < 1310720) : rank n = n.primeCounting := by
  have h : n/32768 < 40 := by omega
  rw [rank, starts_spec _ (by omega), blockCount_spec h (by omega), ← Nat.count_add]
  change Nat.count Nat.Prime _ = Nat.count Nat.Prime (n+1)
  congr 1
  omega

theorem digit_cutoff (n : ℕ) (h : (Nat.digits 10 n.primeCounting).length = 5) : n < 1310720 := by
  have hn := Nat.lt_base_pow_length_digits (b := 10) (m := n.primeCounting) (by decide)
  rw [h] at hn
  have hb := starts_spec 40 (by decide)
  change 100786 = Nat.count Nat.Prime 1310720 at hb
  by_contra! hh
  have big : Nat.count Nat.Prime 1310720 ≤ Nat.count Nat.Prime (n+1) :=
    Nat.count_monotone _ (by omega)
  change Nat.count Nat.Prime (n+1) < 10^5 at hn
  omega

end OMA.PalPrimeSeven

namespace OMA.PalPrimeSeven

def candidate (i : ℕ) :=
  1000001 + 100010*(i/100) + 10100*((i/10)%10) + 1000*(i%10)

theorem seven_form {n : ℕ} (hn : 100 ≤ n) (hlim : n < 1310720)
    (hlen : (Nat.digits 10 n).length = 7) (hp : (Nat.digits 10 n).Palindrome) :
    ∃ i < 400, candidate i = n := by
  have hlow := Nat.base_pow_length_digits_le 10 n (by decide) (by omega)
  rw [hlen] at hlow
  have hv := Nat.ofDigits_digits 10 n
  have hd : ∀ v ∈ Nat.digits 10 n, v < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have hr := hp.reverse_eq
  obtain ⟨a, l, heq, h6⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨b, l, rfl, h5⟩ := List.length_eq_succ_iff.mp h6
  obtain ⟨c, l, rfl, h4⟩ := List.length_eq_succ_iff.mp h5
  obtain ⟨d, l, rfl, h3⟩ := List.length_eq_succ_iff.mp h4
  obtain ⟨e, l, rfl, h2⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨f, l, rfl, h1⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨g, l, rfl, h0⟩ := List.length_eq_succ_iff.mp h1
  obtain rfl := List.length_eq_zero_iff.mp h0
  rw [← heq] at hr hv hd
  simp at hr
  simp only [List.forall_mem_cons,List.not_mem_nil, false_implies, implies_true, and_true] at hd
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil] at hv
  rcases hr with ⟨hga,hfb,hec,_⟩
  have first : a = 1 := by omega
  have hundreds : (100*b+10*c+d)/100 = b := by omega
  have tens : (100*b+10*c+d)/10 = 10*b+c := by omega
  have middle : (10*b+c)%10 = c := by omega
  have ones : (100*b+10*c+d)%10 = d := by omega
  refine ⟨100*b + 10*c + d, by omega, ?_⟩
  rw [candidate, hundreds, tens, middle, ones]
  omega

end OMA.PalPrimeSeven

namespace OMA.PalPrimeSeven

/-- Every seven-digit palindrome below the certified cutoff is covered by one of these tests. -/
def safe (i : ℕ) : Bool :=
  let p := candidate i
  if 1310720 ≤ p then true else
    let k := rank p
    decide (100000 ≤ k ∨ (Nat.digits 10 k).reverse ≠ Nat.digits 10 k ∨
      (p = 1083801 ∧ k = 84548) ∨ (p = 1159511 ∧ k = 89998))

private theorem checked : (List.range 400).all safe = true := by decide +kernel

theorem palindrome_index_cases {n : ℕ} (hn : 100 ≤ n)
    (h7 : (Nat.digits 10 n).length = 7) (hp : (Nat.digits 10 n).Palindrome)
    (h5 : (Nat.digits 10 n.primeCounting).length = 5)
    (hi : (Nat.digits 10 n.primeCounting).Palindrome) :
    (n = 1083801 ∧ n.primeCounting = 84548) ∨ (n = 1159511 ∧ n.primeCounting = 89998) := by
  have cut := digit_cutoff n h5
  obtain ⟨i, hi', he⟩ := seven_form hn cut h7 hp
  have ok := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  have hn' := Nat.lt_base_pow_length_digits (b := 10) (m := n.primeCounting) (by decide)
  rw [h5] at hn'
  simpa [safe, he, Nat.not_le.mpr cut, rank_spec n cut,
    show ¬ 100000 ≤ n.primeCounting by omega, hi.reverse_eq] using ok

end OMA.PalPrimeSeven

theorem OMA.solution : OMA.R_oeis_a002385_R2_H2_R1.H1 := by
  intro n hn hp hq h7 h5
  have cases := OMA.PalPrimeSeven.palindrome_index_cases hn h7 hp.2 h5 hq.2
  have parity := Nat.Prime.eq_two_or_odd hq.1
  rcases cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
