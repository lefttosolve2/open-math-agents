import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1
import Mathlib

-- Credit: @LordMike for the doubling mask idea (`dbl_testBit`) and @Deldor14 for the
-- `R2.H2.R1` reduction. This reduction proves the entire `[2 ^ 24, 2 ^ 28)` range for odd
-- integers not divisible by 3 (`83,886,080` integers) inline via unified `6 m + 1` and `6 m + 5`
-- windowed kernel sieves (10 windows total), leaving `[2 ^ 28, 2 ^ 32)` split cleanly into H1..H4.

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H1_R1

private def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

private theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

private def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => withVal (dbl p j) fun x => x ||| (x <<< (p * 2 ^ j))

private theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, withVal_eq, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

private def g (q : ℕ) : Bool :=
  5 ≤ q && (q % 6 == 1 || q % 6 == 5) &&
    (q ≤ 47 || (q % 5 != 0 && q % 7 != 0 && q % 11 != 0 && q % 13 != 0 &&
      q % 17 != 0 && q % 19 != 0 && q % 23 != 0 && q % 29 != 0 &&
      q % 31 != 0 && q % 37 != 0 && q % 41 != 0 && q % 43 != 0 && q % 47 != 0))

private theorem g_of_prime (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : g p = true := by
  have key : ∀ d, d ∣ p → d = 1 ∨ d = p := fun d hd => hp.eq_one_or_self_of_dvd d hd
  have hp2 : p % 2 ≠ 0 := fun h0 => by
    rcases key 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp3 : p % 3 ≠ 0 := fun h0 => by
    rcases key 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h2le := hp.two_le
  have h5 : 5 ≤ p := by omega
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hmodb : (p % 6 == 1 || p % 6 == 5) = true := by
    rcases hmod with h | h <;> simp [h]
  by_cases hle : p ≤ 47
  · simp [g, h5, hmodb, hle]
  · have hnd : ∀ d, 2 ≤ d → d ≤ 47 → p % d ≠ 0 := fun d hd1 hd2 h0 => by
      rcases key d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have d5 := hnd 5 (by omega) (by omega)
    have d7 := hnd 7 (by omega) (by omega)
    have d11 := hnd 11 (by omega) (by omega)
    have d13 := hnd 13 (by omega) (by omega)
    have d17 := hnd 17 (by omega) (by omega)
    have d19 := hnd 19 (by omega) (by omega)
    have d23 := hnd 23 (by omega) (by omega)
    have d29 := hnd 29 (by omega) (by omega)
    have d31 := hnd 31 (by omega) (by omega)
    have d37 := hnd 37 (by omega) (by omega)
    have d41 := hnd 41 (by omega) (by omega)
    have d43 := hnd 43 (by omega) (by omega)
    have d47 := hnd 47 (by omega) (by omega)
    simp [g, h5, hmodb, d5, d7, d11, d13, d17, d19, d23, d29, d31, d37, d41, d43, d47]

/-- Index `m` of the integer `6 m + c = q ^ 2 * (6 i + c)` for `c ∈ {1, 5}`. -/
private def pos6c (c q i : ℕ) : ℕ := (c * (q * q) - c) / 6 + q * q * i

private theorem pos6c_mono (c : ℕ) {q q' : ℕ} (i : ℕ) (h : q ≤ q') :
    pos6c c q i ≤ pos6c c q' i := by
  have h1 : q * q ≤ q' * q' := Nat.mul_le_mul h h
  have h2 : q * q * i ≤ q' * q' * i := Nat.mul_le_mul_right i h1
  have h3 : c * (q * q) ≤ c * (q' * q') := Nat.mul_le_mul_left c h1
  have h4 : (c * (q * q) - c) / 6 ≤ (c * (q' * q') - c) / 6 := Nat.div_le_div_right (by omega)
  unfold pos6c
  omega

private theorem pos6c_mono_i (c q : ℕ) {i i' : ℕ} (h : i ≤ i') :
    pos6c c q i ≤ pos6c c q i' := by
  have : q * q * i ≤ q * q * i' := Nat.mul_le_mul_left _ h
  unfold pos6c
  omega

private def pj (M s : ℕ) : ℕ := Nat.log2 (M / s) + 1

private def firstOff (c L p : ℕ) : ℕ :=
  let s := p * p
  let b := (c * s - c) / 6
  if L ≤ b then b - L
  else
    let r := (L - b) % s
    if r == 0 then 0 else s - r

private theorem firstOff_spec (c L p i : ℕ) (hp : 0 < p) (hL : L ≤ pos6c c p i) :
    firstOff c L p ≤ pos6c c p i - L ∧ p * p ∣ pos6c c p i - L - firstOff c L p := by
  have hs : 0 < p * p := Nat.mul_pos hp hp
  unfold pos6c at hL ⊢
  unfold firstOff
  dsimp only
  set s := p * p
  set b := (c * s - c) / 6
  split_ifs with h1 h2
  · refine ⟨by omega, ⟨i, by omega⟩⟩
  · have hmod : (L - b) % s = 0 := beq_iff_eq.mp h2
    have hdiv : s * ((L - b) / s) = L - b := by
      have := Nat.div_add_mod (L - b) s
      omega
    have hle : (L - b) / s ≤ i := by
      have : s * ((L - b) / s) ≤ s * i := by omega
      exact Nat.le_of_mul_le_mul_left this hs
    refine ⟨Nat.zero_le _, ⟨i - (L - b) / s, ?_⟩⟩
    have hm : s * (i - (L - b) / s) = s * i - s * ((L - b) / s) := Nat.mul_sub_left_distrib s i _
    omega
  · have hrne : (L - b) % s ≠ 0 := fun h => h2 (beq_iff_eq.mpr h)
    have hrlt : (L - b) % s < s := Nat.mod_lt _ hs
    have hdiv : s * ((L - b) / s) + (L - b) % s = L - b := Nat.div_add_mod (L - b) s
    have hlt : (L - b) / s < i := by
      by_contra hc
      have hle : i ≤ (L - b) / s := by omega
      have : s * i ≤ s * ((L - b) / s) := Nat.mul_le_mul_left s hle
      omega
    have h1' : s * ((L - b) / s + 1) ≤ s * i := Nat.mul_le_mul_left s hlt
    rw [Nat.mul_add, Nat.mul_one] at h1'
    refine ⟨by omega, ⟨i - ((L - b) / s + 1), ?_⟩⟩
    have hm : s * (i - ((L - b) / s + 1)) = s * i - s * ((L - b) / s + 1) :=
      Nat.mul_sub_left_distrib s i _
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

private def smallMaskTree (c L W : ℕ) : ℕ → ℕ → ℕ
  | 0, p =>
    if g p then
      let off := firstOff c L p
      if off < W then dbl (p * p) (pj (W - off) (p * p)) <<< off else 0
    else 0
  | d + 1, lo =>
    withVal (smallMaskTree c L W d lo) fun left =>
      left ||| smallMaskTree c L W d (lo + 2 ^ d)

private theorem smallMaskTree_testBit (c L W : ℕ) : ∀ d lo p i, lo ≤ p → p < lo + 2 ^ d →
    g p = true → L ≤ pos6c c p i → pos6c c p i < L + W →
    (smallMaskTree c L W d lo).testBit (pos6c c p i - L) = true := by
  intro d
  induction d with
  | zero =>
    intro lo p i h1 h2 hg hL hU
    have hp : p = lo := by simp at h2; omega
    subst hp
    have hppos : 0 < p := by
      unfold g at hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      omega
    have hspos : 0 < p * p := Nat.mul_pos hppos hppos
    obtain ⟨hoff_le, ⟨k, hk⟩⟩ := firstOff_spec c L p i hppos hL
    have hoff_lt : firstOff c L p < W := by omega
    rw [smallMaskTree]
    simp only [hg, ↓reduceIte, hoff_lt]
    rw [Nat.testBit_shiftLeft, dbl_testBit _ hspos]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    refine ⟨hoff_le, ⟨k, hk⟩, ?_⟩
    have hlt1 : p * p * k < W - firstOff c L p := by omega
    have hle2 : k ≤ (W - firstOff c L p) / (p * p) :=
      (Nat.le_div_iff_mul_le hspos).2 (by rw [Nat.mul_comm]; omega)
    have hlt2 : k < 2 ^ pj (W - firstOff c L p) (p * p) :=
      lt_of_le_of_lt hle2 Nat.lt_log2_self
    have hlt3 : p * p * k < p * p * 2 ^ pj (W - firstOff c L p) (p * p) :=
      Nat.mul_lt_mul_of_pos_left hlt2 hspos
    omega
  | succ d ih =>
    intro lo p i h1 h2 hg hL hU
    have h2' : p < lo + 2 ^ d + 2 ^ d := by rw [pow_succ] at h2; omega
    rw [smallMaskTree, withVal_eq, Nat.testBit_or, Bool.or_eq_true]
    by_cases hp : p < lo + 2 ^ d
    · left
      exact ih lo p i h1 hp hg hL hU
    · right
      exact ih (lo + 2 ^ d) p i (by omega) h2' hg hL hU

private def triWin (c L W i : ℕ) : ℕ → ℕ → ℕ
  | 0, q =>
    if g q then
      let p := pos6c c q i
      if L ≤ p && p < L + W then 1 else 0
    else 0
  | d + 1, lo =>
    let hi := lo + 2 ^ d
    if pos6c c hi i < L then
      triWin c L W i d hi
    else if L + W ≤ pos6c c lo i then
      0
    else
      let left := triWin c L W i d lo
      let right := triWin c L W i d hi
      let pLo := max L (pos6c c lo i)
      let pHi := max L (pos6c c hi i)
      left ||| (right <<< (pHi - pLo))

private theorem triWin_testBit (c L W i : ℕ) : ∀ d lo q, lo ≤ q → q < lo + 2 ^ d →
    g q = true → L ≤ pos6c c q i → pos6c c q i < L + W →
    (triWin c L W i d lo).testBit (pos6c c q i - max L (pos6c c lo i)) = true := by
  intro d
  induction d with
  | zero =>
    intro lo q h1 h2 hg hL hU
    have hq : q = lo := by simp at h2; omega
    subst hq
    have hmax : max L (pos6c c q i) = pos6c c q i := max_eq_right hL
    rw [hmax, Nat.sub_self, triWin]
    simp [hg, hL, hU]
  | succ d ih =>
    intro lo q h1 h2 hg hL hU
    have h2' : q < lo + 2 ^ d + 2 ^ d := by rw [pow_succ] at h2; omega
    rw [triWin]
    dsimp only
    split_ifs with hlt hge
    · have hhi_le : lo + 2 ^ d ≤ q := by
        by_contra hc
        have := pos6c_mono c i (show q ≤ lo + 2 ^ d by omega)
        omega
      have hm0 : pos6c c lo i ≤ pos6c c (lo + 2 ^ d) i := pos6c_mono c i (by omega)
      have hml : max L (pos6c c lo i) = L := max_eq_left (by omega)
      have hmr : max L (pos6c c (lo + 2 ^ d) i) = L := max_eq_left (by omega)
      have heq : pos6c c q i - max L (pos6c c lo i) = pos6c c q i - max L (pos6c c (lo + 2 ^ d) i) := by
        rw [hml, hmr]
      rw [heq]
      exact ih (lo + 2 ^ d) q hhi_le h2' hg hL hU
    · have := pos6c_mono c i h1
      omega
    · rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hq : q < lo + 2 ^ d
      · left
        exact ih lo q h1 hq hg hL hU
      · right
        have hm1 : pos6c c lo i ≤ pos6c c (lo + 2 ^ d) i := pos6c_mono c i (by omega)
        have hm2 : pos6c c (lo + 2 ^ d) i ≤ pos6c c q i := pos6c_mono c i (by omega)
        have hpl : max L (pos6c c lo i) ≤ max L (pos6c c (lo + 2 ^ d) i) := max_le_max_left L hm1
        have hpr : max L (pos6c c (lo + 2 ^ d) i) ≤ pos6c c q i := max_le hL hm2
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        refine ⟨by omega, ?_⟩
        have he : pos6c c q i - max L (pos6c c lo i) -
            (max L (pos6c c (lo + 2 ^ d) i) - max L (pos6c c lo i)) =
            pos6c c q i - max L (pos6c c (lo + 2 ^ d) i) := by omega
        rw [he]
        exact ih (lo + 2 ^ d) q (by omega) h2' hg hL hU

private def bigWin (c L W D Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let pLo := max L (pos6c c Q i)
    withVal (bigWin c L W D Q i) fun rest =>
      (triWin c L W i D Q <<< (pLo - L)) ||| rest

private theorem bigWin_testBit (c L W D Q : ℕ) : ∀ I i q, i < I → Q ≤ q → q < Q + 2 ^ D →
    g q = true → L ≤ pos6c c q i → pos6c c q i < L + W →
    (bigWin c L W D Q I).testBit (pos6c c q i - L) = true := by
  intro I
  induction I with
  | zero => intro i q hi; omega
  | succ I ih =>
    intro i q hi hQ hD hg hL hU
    rw [bigWin, withVal_eq, Nat.testBit_or, Bool.or_eq_true]
    by_cases hiI : i = I
    · subst hiI
      left
      have hm : pos6c c Q i ≤ pos6c c q i := pos6c_mono c i hQ
      have hpLo : max L (pos6c c Q i) ≤ pos6c c q i := max_le hL hm
      have hLle : L ≤ max L (pos6c c Q i) := le_max_left _ _
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
      refine ⟨by omega, ?_⟩
      have he : pos6c c q i - L - (max L (pos6c c Q i) - L) = pos6c c q i - max L (pos6c c Q i) := by omega
      rw [he]
      exact triWin_testBit c L W i D Q q hQ hD hg hL hU
    · right
      exact ih i q (by omega) hQ hD hg hL hU

private theorem coverWin (c L W DQ D I B : ℕ) (hBD : B < 2 ^ DQ + 2 ^ D)
    (hI : L + W ≤ pos6c c (2 ^ DQ) I) (p i : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpB : p ≤ B)
    (hL : L ≤ pos6c c p i) (hU : pos6c c p i < L + W) :
    (smallMaskTree c L W DQ 0 ||| bigWin c L W D (2 ^ DQ) I).testBit (pos6c c p i - L) = true := by
  have hg := g_of_prime p hp hp2 hp3
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hpQ : p < 2 ^ DQ
  · left
    exact smallMaskTree_testBit c L W DQ 0 p i (Nat.zero_le p) (by simpa using hpQ) hg hL hU
  · right
    have hiI : i < I := by
      by_contra hc
      have h1 : pos6c c (2 ^ DQ) I ≤ pos6c c (2 ^ DQ) i := pos6c_mono_i c (2 ^ DQ) (by omega)
      have h2 : pos6c c (2 ^ DQ) i ≤ pos6c c p i := pos6c_mono c i (by omega)
      omega
    exact bigWin_testBit c L W D (2 ^ DQ) I i p hiI (by omega) (by omega) hg hL hU

private theorem squarefree_of_bit_false (c L W DQ D I B m : ℕ) (hc : c = 1 ∨ c = 5)
    (hBD : B < 2 ^ DQ + 2 ^ D) (hI : L + W ≤ pos6c c (2 ^ DQ) I)
    (hLm : L ≤ m) (hUm : m < L + W) (hBm : 6 * m + c < (B + 1) ^ 2)
    (hbit : (smallMaskTree c L W DQ 0 ||| bigWin c L W D (2 ^ DQ) I).testBit (m - L) = false) :
    Squarefree (6 * m + c) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨u, hu⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hc with rfl | rfl <;> omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    rcases hc with rfl | rfl <;> omega
  have hkey : ∀ d, d ∣ p → d = 1 ∨ d = p := fun d hd => hp.eq_one_or_self_of_dvd d hd
  have hp2m : p % 2 ≠ 0 := fun h0 => by
    rcases hkey 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp3m : p % 3 ≠ 0 := fun h0 => by
    rcases hkey 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h2le := hp.two_le
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hpp6 : p * p % 6 = 1 := by
    rw [Nat.mul_mod]
    rcases hp6 with h | h <;> simp [h]
  have hu6 : u % 6 = c := by
    have h1 : (p * p * u) % 6 = c := by
      rw [← hu]
      rcases hc with rfl | rfl <;> omega
    rw [Nat.mul_mod, hpp6] at h1
    rcases hc with rfl | rfl <;> omega
  obtain ⟨i, hi⟩ : ∃ i, u = 6 * i + c := ⟨u / 6, by rcases hc with rfl | rfl <;> omega⟩
  have hk : 6 * m + c = 6 * (p * p * i) + c * (p * p) := by rw [hu, hi]; ring
  have hcpp : c * (p * p) % 6 = c := by
    rw [Nat.mul_mod, hpp6]
    rcases hc with rfl | rfl <;> norm_num
  have hidx : m = pos6c c p i := by
    unfold pos6c
    have hpp1 : 1 ≤ p * p := by nlinarith
    rcases hc with rfl | rfl <;> omega
  have hpB : p ≤ B := by
    have hle : p * p ≤ 6 * m + c := by
      rw [hk]
      rcases hc with rfl | rfl <;> omega
    by_contra hc'
    have : (B + 1) ^ 2 ≤ p * p := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have htrue := coverWin c L W DQ D I B hBD hI p i hp hp2 hp3 hpB (by omega) (by omega)
  rw [← hidx, hbit] at htrue
  exact Bool.false_ne_true htrue

-- Case A: n = 6 j + 5 -> k = 6 (j - s) + 1 with 6 s + 4 = 2 ^ l (8 even powers l = 2..16)
private def badA8 (O : ℕ) : ℕ :=
  O &&& (O <<< 2) &&& (O <<< 10) &&& (O <<< 42) &&&
    (O <<< 170) &&& (O <<< 682) &&& (O <<< 2730) &&& (O <<< 10922)

private theorem badA8_false (O b : ℕ) (hb : 10922 ≤ b) (h : (badA8 O).testBit b = false) :
    ∃ s l : ℕ, s ≤ 10922 ∧ 6 * s + 4 = 2 ^ l ∧ O.testBit (b - s) = false := by
  unfold badA8 at h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, ge_iff_le,
    show 2 ≤ b by omega, show 10 ≤ b by omega, show 42 ≤ b by omega,
    show 170 ≤ b by omega, show 682 ≤ b by omega, show 2730 ≤ b by omega,
    hb, decide_true, Bool.true_and] at h
  rcases Bool.and_eq_false_iff.mp h with h | h
  · rcases Bool.and_eq_false_iff.mp h with h | h
    · rcases Bool.and_eq_false_iff.mp h with h | h
      · rcases Bool.and_eq_false_iff.mp h with h | h
        · rcases Bool.and_eq_false_iff.mp h with h | h
          · rcases Bool.and_eq_false_iff.mp h with h | h
            · rcases Bool.and_eq_false_iff.mp h with h | h
              · exact ⟨0, 2, by omega, by norm_num, by simpa using h⟩
              · exact ⟨2, 4, by omega, by norm_num, h⟩
            · exact ⟨10, 6, by omega, by norm_num, h⟩
          · exact ⟨42, 8, by omega, by norm_num, h⟩
        · exact ⟨170, 10, by omega, by norm_num, h⟩
      · exact ⟨682, 12, by omega, by norm_num, h⟩
    · exact ⟨2730, 14, by omega, by norm_num, h⟩
  · exact ⟨10922, 16, by omega, by norm_num, h⟩

private def checkWinA (M0 N DQ D I : ℕ) : Bool :=
  let Q := 2 ^ DQ
  let L := M0 - 10922
  let W := N + 10922
  withVal (smallMaskTree 1 L W DQ 0 ||| bigWin 1 L W D Q I) fun O =>
    ((badA8 O >>> 10922) &&& (2 ^ N - 1)) == 0

private theorem keyWinA (M0 N DQ D I B : ℕ) (hc : checkWinA M0 N DQ D I = true)
    (hM0 : 10922 ≤ M0) (hB : 6 * (M0 + N - 1) + 1 < (B + 1) ^ 2)
    (hBD : B < 2 ^ DQ + 2 ^ D) (hI : M0 + N ≤ pos6c 1 (2 ^ DQ) I)
    (j : ℕ) (hj1 : M0 ≤ j) (hj2 : j < M0 + N) :
    ∃ k l : ℕ, Squarefree k ∧ 6 * j + 5 = k + 2 ^ l := by
  have hLW : M0 - 10922 + (N + 10922) = M0 + N := by omega
  rw [checkWinA, withVal_eq, beq_iff_eq] at hc
  have ht : j - M0 < N := by omega
  have hbit := congrArg (fun x => Nat.testBit x (j - M0)) hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit] at hbit
  rw [decide_eq_true ht, Bool.and_true] at hbit
  obtain ⟨s, l, hs, hsl, hO⟩ := badA8_false _ (10922 + (j - M0)) (by omega) hbit
  refine ⟨6 * (j - s) + 1, l, ?_, by omega⟩
  have heq : j - s - (M0 - 10922) = 10922 + (j - M0) - s := by omega
  rw [← heq] at hO
  exact squarefree_of_bit_false 1 (M0 - 10922) (N + 10922) DQ D I B (j - s) (Or.inl rfl)
    hBD (by rw [hLW]; exact hI) (by omega) (by omega) (by omega) hO

-- Case B: n = 6 j + 1 -> k = 6 (j - s) + 5 with 6 s = 2 ^ l + 4 (6 odd powers l = 1..11)
private def badB6 (O : ℕ) : ℕ :=
  (O <<< 1) &&& (O <<< 2) &&& (O <<< 6) &&& (O <<< 22) &&& (O <<< 86) &&& (O <<< 342)

private theorem badB6_false (O b : ℕ) (hb : 342 ≤ b) (h : (badB6 O).testBit b = false) :
    ∃ s l : ℕ, s ≤ 342 ∧ 6 * s = 2 ^ l + 4 ∧ O.testBit (b - s) = false := by
  unfold badB6 at h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, ge_iff_le,
    show 1 ≤ b by omega, show 2 ≤ b by omega, show 6 ≤ b by omega,
    show 22 ≤ b by omega, show 86 ≤ b by omega, hb, decide_true, Bool.true_and] at h
  rcases Bool.and_eq_false_iff.mp h with h | h
  · rcases Bool.and_eq_false_iff.mp h with h | h
    · rcases Bool.and_eq_false_iff.mp h with h | h
      · rcases Bool.and_eq_false_iff.mp h with h | h
        · rcases Bool.and_eq_false_iff.mp h with h | h
          · exact ⟨1, 1, by omega, by norm_num, h⟩
          · exact ⟨2, 3, by omega, by norm_num, h⟩
        · exact ⟨6, 5, by omega, by norm_num, h⟩
      · exact ⟨22, 7, by omega, by norm_num, h⟩
    · exact ⟨86, 9, by omega, by norm_num, h⟩
  · exact ⟨342, 11, by omega, by norm_num, h⟩

private def checkWinB (M0 N DQ D I : ℕ) : Bool :=
  let Q := 2 ^ DQ
  let L := M0 - 342
  let W := N + 342
  withVal (smallMaskTree 5 L W DQ 0 ||| bigWin 5 L W D Q I) fun O =>
    ((badB6 O >>> 342) &&& (2 ^ N - 1)) == 0

private theorem keyWinB (M0 N DQ D I B : ℕ) (hc : checkWinB M0 N DQ D I = true)
    (hM0 : 342 ≤ M0) (hB : 6 * (M0 + N - 1) + 5 < (B + 1) ^ 2)
    (hBD : B < 2 ^ DQ + 2 ^ D) (hI : M0 + N ≤ pos6c 5 (2 ^ DQ) I)
    (j : ℕ) (hj1 : M0 ≤ j) (hj2 : j < M0 + N) :
    ∃ k l : ℕ, Squarefree k ∧ 6 * j + 1 = k + 2 ^ l := by
  have hLW : M0 - 342 + (N + 342) = M0 + N := by omega
  rw [checkWinB, withVal_eq, beq_iff_eq] at hc
  have ht : j - M0 < N := by omega
  have hbit := congrArg (fun x => Nat.testBit x (j - M0)) hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit] at hbit
  rw [decide_eq_true ht, Bool.and_true] at hbit
  obtain ⟨s, l, hs, hsl, hO⟩ := badB6_false _ (342 + (j - M0)) (by omega) hbit
  refine ⟨6 * (j - s) + 5, l, ?_, by omega⟩
  have heq : j - s - (M0 - 342) = 342 + (j - M0) - s := by omega
  rw [← heq] at hO
  exact squarefree_of_bit_false 5 (M0 - 342) (N + 342) DQ D I B (j - s) (Or.inr rfl)
    hBD (by rw [hLW]; exact hI) (by omega) (by omega) (by omega) hO

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winA_0 : checkWinA 2796202 8388608 11 13 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winA_1 : checkWinA 11184810 8388608 11 14 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winA_2 : checkWinA 19573418 8388608 11 14 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winA_3 : checkWinA 27962026 8388608 11 14 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winA_4 : checkWinA 36350634 8388608 11 14 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winB_0 : checkWinB 2796203 8388608 11 13 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winB_1 : checkWinB 11184811 8388608 11 14 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winB_2 : checkWinB 19573419 8388608 11 14 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winB_3 : checkWinB 27962027 8388608 11 14 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem winB_4 : checkWinB 36350635 8388608 11 14 10 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem below28 (n : ℕ) (hn : Odd n) (hlo : 2 ^ 24 ≤ n) (hhi : n < 2 ^ 28)
    (h3 : ¬ 3 ∣ n) : ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  obtain ⟨r, hr⟩ := hn
  have hmod : n % 6 = 1 ∨ n % 6 = 5 := by
    have : n % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  set j := n / 6
  rcases hmod with h1 | h5
  · have hn6 : n = 6 * j + 1 := by omega
    have hjlo : 2796203 ≤ j := by omega
    have hjhi : j < 44739243 := by omega
    rw [hn6]
    by_cases h_winB_0_2 : j < 27962027
    · by_cases h_winB_0_1 : j < 19573419
      · by_cases h_winB_0_0 : j < 11184811
        · exact keyWinB 2796203 8388608 11 13 2 8192 winB_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
        · exact keyWinB 11184811 8388608 11 14 4 10836 winB_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
      · exact keyWinB 19573419 8388608 11 14 6 12952 winB_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
    · by_cases h_winB_3_3 : j < 36350635
      · exact keyWinB 27962027 8388608 11 14 8 14768 winB_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
      · exact keyWinB 36350635 8388608 11 14 10 16384 winB_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
  · have hn6 : n = 6 * j + 5 := by omega
    have hjlo : 2796202 ≤ j := by omega
    have hjhi : j < 44739242 := by omega
    rw [hn6]
    by_cases h_winA_0_2 : j < 27962026
    · by_cases h_winA_0_1 : j < 19573418
      · by_cases h_winA_0_0 : j < 11184810
        · exact keyWinA 2796202 8388608 11 13 3 8191 winA_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
        · exact keyWinA 11184810 8388608 11 14 5 10836 winA_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
      · exact keyWinA 19573418 8388608 11 14 7 12952 winA_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
    · by_cases h_winA_3_3 : j < 36350634
      · exact keyWinA 27962026 8388608 11 14 9 14768 winA_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)
      · exact keyWinA 36350634 8388608 11 14 11 16383 winA_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6c]) j (by omega) (by omega)

/-- Odd numbers not divisible by 3 from `2 ^ 28` up to `2 ^ 29`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 28 ≤ n → n < 2 ^ 29 → ¬ 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd numbers not divisible by 3 from `2 ^ 29` up to `2 ^ 30`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 29 ≤ n → n < 2 ^ 30 → ¬ 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd numbers not divisible by 3 from `2 ^ 30` up to `2 ^ 31`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 30 ≤ n → n < 2 ^ 31 → ¬ 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd numbers not divisible by 3 from `2 ^ 31` up to `2 ^ 32`. -/
def H4 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 31 ≤ n → n < 2 ^ 32 → ¬ 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1.H1 := by
  intro h28 h29 h30 h31 n hn hlo h32 h3
  by_cases h0 : n < 2 ^ 28
  · exact below28 n hn hlo h0 h3
  · by_cases h1 : n < 2 ^ 29
    · exact h28 n hn (by omega) h1 h3
    · by_cases h2 : n < 2 ^ 30
      · exact h29 n hn (by omega) h2 h3
      · by_cases h4 : n < 2 ^ 31
        · exact h30 n hn (by omega) h4 h3
        · exact h31 n hn (by omega) h32 h3

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H1_R1
