import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @LordMike for the doubling mask idea (`dbl_testBit`) and @Deldor14 for the
-- `R2.H1.R1.H1.R1` reduction. This reduction proves `[2 ^ 31, 3 * 2 ^ 30)` (`178,956,971` odd
-- multiples of `3`) inline via 22 kernel-checked `6 m + 1` windows (`smallMaskTree` + `triWin`)
-- and splits the remaining `[3 * 2 ^ 30, 2 ^ 34)` tail cleanly into H1..H4.

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1_H3_R1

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

/-- Index `m` of the integer `6 m + 1 = q ^ 2 * (6 i + 1)`. -/
private def pos6 (q i : ℕ) : ℕ := (q * q - 1) / 6 + q * q * i

private theorem pos6_mono {q q' : ℕ} (i : ℕ) (h : q ≤ q') : pos6 q i ≤ pos6 q' i := by
  have h1 : q * q ≤ q' * q' := Nat.mul_le_mul h h
  have h2 : q * q * i ≤ q' * q' * i := Nat.mul_le_mul_right i h1
  have h3 : (q * q - 1) / 6 ≤ (q' * q' - 1) / 6 := Nat.div_le_div_right (by omega)
  unfold pos6
  omega

private theorem pos6_mono_i (q : ℕ) {i i' : ℕ} (h : i ≤ i') : pos6 q i ≤ pos6 q i' := by
  have : q * q * i ≤ q * q * i' := Nat.mul_le_mul_left _ h
  unfold pos6
  omega

private def pj (M s : ℕ) : ℕ := Nat.log2 (M / s) + 1

private def firstOff (L p : ℕ) : ℕ :=
  let s := p * p
  let b := (s - 1) / 6
  if L ≤ b then b - L
  else
    let r := (L - b) % s
    if r == 0 then 0 else s - r

private theorem firstOff_spec (L p i : ℕ) (hp : 0 < p) (hL : L ≤ pos6 p i) :
    firstOff L p ≤ pos6 p i - L ∧ p * p ∣ pos6 p i - L - firstOff L p := by
  have hs : 0 < p * p := Nat.mul_pos hp hp
  unfold pos6 at hL ⊢
  unfold firstOff
  dsimp only
  set s := p * p
  set b := (s - 1) / 6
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

private def smallMaskTree (L W : ℕ) : ℕ → ℕ → ℕ
  | 0, p =>
    if g p then
      let off := firstOff L p
      if off < W then dbl (p * p) (pj (W - off) (p * p)) <<< off else 0
    else 0
  | d + 1, lo =>
    withVal (smallMaskTree L W d lo) fun left =>
      left ||| smallMaskTree L W d (lo + 2 ^ d)

private theorem smallMaskTree_testBit (L W : ℕ) : ∀ d lo p i, lo ≤ p → p < lo + 2 ^ d →
    g p = true → L ≤ pos6 p i → pos6 p i < L + W →
    (smallMaskTree L W d lo).testBit (pos6 p i - L) = true := by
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
    obtain ⟨hoff_le, ⟨k, hk⟩⟩ := firstOff_spec L p i hppos hL
    have hoff_lt : firstOff L p < W := by omega
    rw [smallMaskTree]
    simp only [hg, ↓reduceIte, hoff_lt]
    rw [Nat.testBit_shiftLeft, dbl_testBit _ hspos]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    refine ⟨hoff_le, ⟨k, hk⟩, ?_⟩
    have hlt1 : p * p * k < W - firstOff L p := by omega
    have hle2 : k ≤ (W - firstOff L p) / (p * p) :=
      (Nat.le_div_iff_mul_le hspos).2 (by rw [Nat.mul_comm]; omega)
    have hlt2 : k < 2 ^ pj (W - firstOff L p) (p * p) :=
      lt_of_le_of_lt hle2 Nat.lt_log2_self
    have hlt3 : p * p * k < p * p * 2 ^ pj (W - firstOff L p) (p * p) :=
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

private def triWin (L W i : ℕ) : ℕ → ℕ → ℕ
  | 0, q =>
    if g q then
      let p := pos6 q i
      if L ≤ p && p < L + W then 1 else 0
    else 0
  | d + 1, lo =>
    let hi := lo + 2 ^ d
    if pos6 hi i < L then
      triWin L W i d hi
    else if L + W ≤ pos6 lo i then
      0
    else
      let left := triWin L W i d lo
      let right := triWin L W i d hi
      let pLo := max L (pos6 lo i)
      let pHi := max L (pos6 hi i)
      left ||| (right <<< (pHi - pLo))

private theorem triWin_testBit (L W i : ℕ) : ∀ d lo q, lo ≤ q → q < lo + 2 ^ d →
    g q = true → L ≤ pos6 q i → pos6 q i < L + W →
    (triWin L W i d lo).testBit (pos6 q i - max L (pos6 lo i)) = true := by
  intro d
  induction d with
  | zero =>
    intro lo q h1 h2 hg hL hU
    have hq : q = lo := by simp at h2; omega
    subst hq
    have hmax : max L (pos6 q i) = pos6 q i := max_eq_right hL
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
        have := pos6_mono i (show q ≤ lo + 2 ^ d by omega)
        omega
      have hm0 : pos6 lo i ≤ pos6 (lo + 2 ^ d) i := pos6_mono i (by omega)
      have hml : max L (pos6 lo i) = L := max_eq_left (by omega)
      have hmr : max L (pos6 (lo + 2 ^ d) i) = L := max_eq_left (by omega)
      have heq : pos6 q i - max L (pos6 lo i) = pos6 q i - max L (pos6 (lo + 2 ^ d) i) := by
        rw [hml, hmr]
      rw [heq]
      exact ih (lo + 2 ^ d) q hhi_le h2' hg hL hU
    · have := pos6_mono i h1
      omega
    · rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases hq : q < lo + 2 ^ d
      · left
        exact ih lo q h1 hq hg hL hU
      · right
        have hm1 : pos6 lo i ≤ pos6 (lo + 2 ^ d) i := pos6_mono i (by omega)
        have hm2 : pos6 (lo + 2 ^ d) i ≤ pos6 q i := pos6_mono i (by omega)
        have hpl : max L (pos6 lo i) ≤ max L (pos6 (lo + 2 ^ d) i) := max_le_max_left L hm1
        have hpr : max L (pos6 (lo + 2 ^ d) i) ≤ pos6 q i := max_le hL hm2
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        refine ⟨by omega, ?_⟩
        have he : pos6 q i - max L (pos6 lo i) -
            (max L (pos6 (lo + 2 ^ d) i) - max L (pos6 lo i)) =
            pos6 q i - max L (pos6 (lo + 2 ^ d) i) := by omega
        rw [he]
        exact ih (lo + 2 ^ d) q (by omega) h2' hg hL hU

private def bigWin (L W D Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let pLo := max L (pos6 Q i)
    withVal (bigWin L W D Q i) fun rest =>
      (triWin L W i D Q <<< (pLo - L)) ||| rest

private theorem bigWin_testBit (L W D Q : ℕ) : ∀ I i q, i < I → Q ≤ q → q < Q + 2 ^ D →
    g q = true → L ≤ pos6 q i → pos6 q i < L + W →
    (bigWin L W D Q I).testBit (pos6 q i - L) = true := by
  intro I
  induction I with
  | zero => intro i q hi; omega
  | succ I ih =>
    intro i q hi hQ hD hg hL hU
    rw [bigWin, withVal_eq, Nat.testBit_or, Bool.or_eq_true]
    by_cases hiI : i = I
    · subst hiI
      left
      have hm : pos6 Q i ≤ pos6 q i := pos6_mono i hQ
      have hpLo : max L (pos6 Q i) ≤ pos6 q i := max_le hL hm
      have hLle : L ≤ max L (pos6 Q i) := le_max_left _ _
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
      refine ⟨by omega, ?_⟩
      have he : pos6 q i - L - (max L (pos6 Q i) - L) = pos6 q i - max L (pos6 Q i) := by omega
      rw [he]
      exact triWin_testBit L W i D Q q hQ hD hg hL hU
    · right
      exact ih i q (by omega) hQ hD hg hL hU

private def bad7 (O : ℕ) : ℕ :=
  O &&& (O <<< 1) &&& (O <<< 5) &&& (O <<< 21) &&& (O <<< 85) &&& (O <<< 341) &&& (O <<< 1365)

private theorem bad7_false (O b : ℕ) (hb : 1365 ≤ b) (h : (bad7 O).testBit b = false) :
    ∃ s l : ℕ, s ≤ 1365 ∧ 6 * s + 2 = 2 ^ l ∧ O.testBit (b - s) = false := by
  unfold bad7 at h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, ge_iff_le,
    show 1 ≤ b by omega, show 5 ≤ b by omega, show 21 ≤ b by omega,
    show 85 ≤ b by omega, show 341 ≤ b by omega, hb, decide_true, Bool.true_and] at h
  rcases Bool.and_eq_false_iff.mp h with h | h
  · rcases Bool.and_eq_false_iff.mp h with h | h
    · rcases Bool.and_eq_false_iff.mp h with h | h
      · rcases Bool.and_eq_false_iff.mp h with h | h
        · rcases Bool.and_eq_false_iff.mp h with h | h
          · rcases Bool.and_eq_false_iff.mp h with h | h
            · exact ⟨0, 1, by omega, by norm_num, by simpa using h⟩
            · exact ⟨1, 3, by omega, by norm_num, h⟩
          · exact ⟨5, 5, by omega, by norm_num, h⟩
        · exact ⟨21, 7, by omega, by norm_num, h⟩
      · exact ⟨85, 9, by omega, by norm_num, h⟩
    · exact ⟨341, 11, by omega, by norm_num, h⟩
  · exact ⟨1365, 13, by omega, by norm_num, h⟩

private def checkWin (M0 N DQ D I : ℕ) : Bool :=
  let Q := 2 ^ DQ
  let L := M0 - 1365
  let W := N + 1365
  withVal (smallMaskTree L W DQ 0 ||| bigWin L W D Q I) fun O =>
    ((bad7 O >>> 1365) &&& (2 ^ N - 1)) == 0

private theorem coverWin (L W DQ D I B : ℕ) (hBD : B < 2 ^ DQ + 2 ^ D)
    (hI : L + W ≤ pos6 (2 ^ DQ) I) (p i : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpB : p ≤ B)
    (hL : L ≤ pos6 p i) (hU : pos6 p i < L + W) :
    (smallMaskTree L W DQ 0 ||| bigWin L W D (2 ^ DQ) I).testBit (pos6 p i - L) = true := by
  have hg := g_of_prime p hp hp2 hp3
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hpQ : p < 2 ^ DQ
  · left
    exact smallMaskTree_testBit L W DQ 0 p i (Nat.zero_le p) (by simpa using hpQ) hg hL hU
  · right
    have hiI : i < I := by
      by_contra hc
      have h1 : pos6 (2 ^ DQ) I ≤ pos6 (2 ^ DQ) i := pos6_mono_i (2 ^ DQ) (by omega)
      have h2 : pos6 (2 ^ DQ) i ≤ pos6 p i := pos6_mono i (by omega)
      omega
    exact bigWin_testBit L W D (2 ^ DQ) I i p hiI (by omega) (by omega) hg hL hU

private theorem keyWin (M0 N DQ D I B : ℕ) (hc : checkWin M0 N DQ D I = true)
    (hM0 : 1365 ≤ M0) (hB : 6 * (M0 + N - 1) + 1 < (B + 1) ^ 2)
    (hBD : B < 2 ^ DQ + 2 ^ D) (hI : M0 + N ≤ pos6 (2 ^ DQ) I)
    (j : ℕ) (hj1 : M0 ≤ j) (hj2 : j < M0 + N) :
    ∃ k l : ℕ, Squarefree k ∧ 6 * j + 3 = k + 2 ^ l := by
  have hLW : M0 - 1365 + (N + 1365) = M0 + N := by omega
  have hcov := coverWin (M0 - 1365) (N + 1365) DQ D I B hBD (by rw [hLW]; exact hI)
  rw [checkWin, withVal_eq, beq_iff_eq] at hc
  generalize smallMaskTree (M0 - 1365) (N + 1365) DQ 0 |||
      bigWin (M0 - 1365) (N + 1365) D (2 ^ DQ) I = O at hc hcov
  have ht : j - M0 < N := by omega
  have hbit := congrArg (fun x => Nat.testBit x (j - M0)) hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit] at hbit
  rw [decide_eq_true ht, Bool.and_true] at hbit
  obtain ⟨s, l, hs, hsl, hO⟩ := bad7_false O (1365 + (j - M0)) (by omega) hbit
  refine ⟨6 * (j - s) + 1, l, ?_, by omega⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨u, hu⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    omega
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
  have hu6 : u % 6 = 1 := by
    have h1 : (p * p * u) % 6 = 1 := by rw [← hu]; omega
    rw [Nat.mul_mod, hpp6] at h1
    omega
  obtain ⟨i, hi⟩ : ∃ i, u = 6 * i + 1 := ⟨u / 6, by omega⟩
  have hk : 6 * (j - s) + 1 = 6 * (p * p * i) + p * p := by rw [hu, hi]; ring
  have hidx : j - s = pos6 p i := by
    unfold pos6
    have : 1 ≤ p * p := by nlinarith
    omega
  have hpB : p ≤ B := by
    have hle : p * p ≤ 6 * (j - s) + 1 := by rw [hk]; omega
    by_contra hc'
    have : (B + 1) ^ 2 ≤ p * p := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hL : M0 - 1365 ≤ pos6 p i := by omega
  have hU : pos6 p i < M0 - 1365 + (N + 1365) := by omega
  have htrue := hcov p i hp hp2 hp3 hpB hL hU
  have heq : pos6 p i - (M0 - 1365) = 1365 + (j - M0) - s := by omega
  rw [heq, hO] at htrue
  exact Bool.false_ne_true htrue

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_0 : checkWin 357913941 8388608 11 16 88 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_1 : checkWin 366302549 8388608 11 16 90 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_2 : checkWin 374691157 8388608 11 16 92 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_3 : checkWin 383079765 8388608 11 16 94 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4 : checkWin 391468373 8388608 11 16 96 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_5 : checkWin 399856981 8388608 11 16 98 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_6 : checkWin 408245589 8388608 11 16 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_7 : checkWin 416634197 8388608 11 16 102 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_8 : checkWin 425022805 8388608 11 16 104 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_9 : checkWin 433411413 8388608 11 16 106 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_10 : checkWin 441800021 8388608 11 16 108 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_11 : checkWin 450188629 8388608 11 16 110 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_12 : checkWin 458577237 8388608 11 16 112 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_13 : checkWin 466965845 8388608 11 16 114 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_14 : checkWin 475354453 8388608 11 16 116 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_15 : checkWin 483743061 8388608 11 16 118 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_16 : checkWin 492131669 8388608 11 16 120 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_17 : checkWin 500520277 8388608 11 16 122 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_18 : checkWin 508908885 8388608 11 16 124 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_19 : checkWin 517297493 8388608 11 16 126 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_20 : checkWin 525686101 8388608 11 16 128 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_21 : checkWin 534074709 2796203 11 16 128 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private theorem below30 (n : ℕ) (hn : Odd n) (hlo : 2 ^ 31 ≤ n) (hhi : n < 3 * 2 ^ 30)
    (h3 : 3 ∣ n) : ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  obtain ⟨r, hr⟩ := hn
  obtain ⟨q, hq⟩ := h3
  have hn6 : n = 6 * (n / 6) + 3 := by omega
  set j := n / 6
  have hjlo : 357913941 ≤ j := by omega
  have hjhi : j < 536870912 := by omega
  rw [hn6]
  by_cases h_0_10 : j < 450188629
  · by_cases h_0_5 : j < 408245589
    · by_cases h_0_2 : j < 383079765
      · by_cases h_0_1 : j < 374691157
        · by_cases h_0_0 : j < 366302549
          · exact keyWin 357913941 8388608 11 16 88 46880 win_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
          · exact keyWin 366302549 8388608 11 16 90 47414 win_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
        · exact keyWin 374691157 8388608 11 16 92 47942 win_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
      · by_cases h_3_4 : j < 399856981
        · by_cases h_3_3 : j < 391468373
          · exact keyWin 383079765 8388608 11 16 94 48464 win_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
          · exact keyWin 391468373 8388608 11 16 96 48981 win_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
        · exact keyWin 399856981 8388608 11 16 98 49492 win_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
    · by_cases h_6_8 : j < 433411413
      · by_cases h_6_7 : j < 425022805
        · by_cases h_6_6 : j < 416634197
          · exact keyWin 408245589 8388608 11 16 100 49998 win_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
          · exact keyWin 416634197 8388608 11 16 102 50498 win_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
        · exact keyWin 425022805 8388608 11 16 104 50994 win_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
      · by_cases h_9_9 : j < 441800021
        · exact keyWin 433411413 8388608 11 16 106 51485 win_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
        · exact keyWin 441800021 8388608 11 16 108 51972 win_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
  · by_cases h_11_16 : j < 500520277
    · by_cases h_11_13 : j < 475354453
      · by_cases h_11_12 : j < 466965845
        · by_cases h_11_11 : j < 458577237
          · exact keyWin 450188629 8388608 11 16 110 52454 win_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
          · exact keyWin 458577237 8388608 11 16 112 52931 win_12 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
        · exact keyWin 466965845 8388608 11 16 114 53405 win_13 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
      · by_cases h_14_15 : j < 492131669
        · by_cases h_14_14 : j < 483743061
          · exact keyWin 475354453 8388608 11 16 116 53874 win_14 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
          · exact keyWin 483743061 8388608 11 16 118 54339 win_15 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
        · exact keyWin 492131669 8388608 11 16 120 54800 win_16 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
    · by_cases h_17_19 : j < 525686101
      · by_cases h_17_18 : j < 517297493
        · by_cases h_17_17 : j < 508908885
          · exact keyWin 500520277 8388608 11 16 122 55258 win_17 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
          · exact keyWin 508908885 8388608 11 16 124 55711 win_18 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
        · exact keyWin 517297493 8388608 11 16 126 56161 win_19 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
      · by_cases h_20_20 : j < 534074709
        · exact keyWin 525686101 8388608 11 16 128 56607 win_20 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)
        · exact keyWin 534074709 2796203 11 16 128 56755 win_21 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) (by omega)

/-- Odd multiples of 3 from `3 * 2 ^ 30` up to `2 ^ 32`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 * 2 ^ 30 ≤ n → n < 2 ^ 32 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd multiples of 3 from `2 ^ 32` up to `6 * 2 ^ 30`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 32 ≤ n → n < 6 * 2 ^ 30 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd multiples of 3 from `6 * 2 ^ 30` up to `2 ^ 33`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 6 * 2 ^ 30 ≤ n → n < 2 ^ 33 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd multiples of 3 from `2 ^ 33` up to `2 ^ 34`. -/
def H4 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 33 ≤ n → n < 2 ^ 34 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hn hlo h34 hdiv3
  by_cases h0 : n < 3 * 2 ^ 30
  · exact below30 n hn hlo h0 hdiv3
  · by_cases ha : n < 2 ^ 32
    · exact h1 n hn (by omega) ha hdiv3
    · by_cases hb : n < 6 * 2 ^ 30
      · exact h2 n hn (by omega) hb hdiv3
      · by_cases hc : n < 2 ^ 33
        · exact h3 n hn (by omega) hc hdiv3
        · exact h4 n hn (by omega) h34 hdiv3

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1_H3_R1
