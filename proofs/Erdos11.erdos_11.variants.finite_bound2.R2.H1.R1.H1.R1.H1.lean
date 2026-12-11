import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @LordMike for the doubling mask idea (`dbl_testBit`) and @Deldor14 for the
-- `R2.H1.R1.H1.R1` reduction. This proof restricts to the `6 m + 1` residue class for odd
-- multiples of `3` (`n = 6 j + 3`, subtracting `2 ^ (2 r + 1)` for `r = 0..5`) and partitions
-- `[2 ^ 24, 2 ^ 28)` into 10 kernel-checked windows of `4,194,304` indices each.

namespace OMA.E11R2H1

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
    (q ≤ 23 || (q % 5 != 0 && q % 7 != 0 && q % 11 != 0 && q % 13 != 0 &&
      q % 17 != 0 && q % 19 != 0 && q % 23 != 0))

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
  by_cases hle : p ≤ 23
  · simp [g, h5, hmodb, hle]
  · have hnd : ∀ d, 2 ≤ d → d ≤ 23 → p % d ≠ 0 := fun d hd1 hd2 h0 => by
      rcases key d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have d5 := hnd 5 (by omega) (by omega)
    have d7 := hnd 7 (by omega) (by omega)
    have d11 := hnd 11 (by omega) (by omega)
    have d13 := hnd 13 (by omega) (by omega)
    have d17 := hnd 17 (by omega) (by omega)
    have d19 := hnd 19 (by omega) (by omega)
    have d23 := hnd 23 (by omega) (by omega)
    simp [g, h5, hmodb, d5, d7, d11, d13, d17, d19, d23]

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

private def smallMask (L W : ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 =>
    if g p then
      let off := firstOff L p
      if off < W then
        withVal (smallMask L W p) fun rest =>
          (dbl (p * p) (pj (W - off) (p * p)) <<< off) ||| rest
      else smallMask L W p
    else smallMask L W p

private theorem smallMask_testBit (L W : ℕ) : ∀ t p i, p < t → g p = true →
    L ≤ pos6 p i → pos6 p i < L + W → (smallMask L W t).testBit (pos6 p i - L) = true := by
  intro t
  induction t with
  | zero => intro p i hp; omega
  | succ t ih =>
    intro p i hp hg hL hU
    rw [smallMask]
    by_cases hpt : p = t
    · subst hpt
      have hppos : 0 < p := by
        unfold g at hg
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        omega
      have hspos : 0 < p * p := Nat.mul_pos hppos hppos
      obtain ⟨hoff_le, ⟨k, hk⟩⟩ := firstOff_spec L p i hppos hL
      have hoff_lt : firstOff L p < W := by omega
      simp only [hg, ↓reduceIte, hoff_lt, withVal_eq, Nat.testBit_or, Bool.or_eq_true]
      left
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
    · have hrec := ih p i (by omega) hg hL hU
      dsimp only
      split_ifs
      · rw [withVal_eq, Nat.testBit_or, hrec, Bool.or_true]
      · exact hrec
      · exact hrec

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

private def bad6 (O : ℕ) : ℕ :=
  O &&& (O <<< 1) &&& (O <<< 5) &&& (O <<< 21) &&& (O <<< 85) &&& (O <<< 341)

private theorem bad6_false (O b : ℕ) (hb : 341 ≤ b) (h : (bad6 O).testBit b = false) :
    ∃ s l : ℕ, s ≤ 341 ∧ 6 * s + 2 = 2 ^ l ∧ O.testBit (b - s) = false := by
  unfold bad6 at h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, ge_iff_le,
    show 1 ≤ b by omega, show 5 ≤ b by omega, show 21 ≤ b by omega,
    show 85 ≤ b by omega, hb, decide_true, Bool.true_and] at h
  rcases Bool.and_eq_false_iff.mp h with h | h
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

private def checkWin (M0 N Q D I : ℕ) : Bool :=
  let L := M0 - 341
  let W := N + 341
  withVal (smallMask L W Q ||| bigWin L W D Q I) fun O =>
    ((bad6 O >>> 341) &&& (2 ^ N - 1)) == 0

private theorem coverWin (L W Q D I B : ℕ) (hBD : B < Q + 2 ^ D) (hI : L + W ≤ pos6 Q I)
    (p i : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpB : p ≤ B)
    (hL : L ≤ pos6 p i) (hU : pos6 p i < L + W) :
    (smallMask L W Q ||| bigWin L W D Q I).testBit (pos6 p i - L) = true := by
  have hg := g_of_prime p hp hp2 hp3
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hpQ : p < Q
  · left
    exact smallMask_testBit L W Q p i hpQ hg hL hU
  · right
    have hiI : i < I := by
      by_contra hc
      have h1 : pos6 Q I ≤ pos6 Q i := pos6_mono_i Q (by omega)
      have h2 : pos6 Q i ≤ pos6 p i := pos6_mono i (by omega)
      omega
    exact bigWin_testBit L W D Q I i p hiI (by omega) (by omega) hg hL hU

private theorem keyWin (M0 N Q D I B : ℕ) (hc : checkWin M0 N Q D I = true)
    (hM0 : 341 ≤ M0) (hB : 6 * (M0 + N - 1) + 1 < (B + 1) ^ 2)
    (hBD : B < Q + 2 ^ D) (hI : M0 + N ≤ pos6 Q I)
    (j : ℕ) (hj1 : M0 ≤ j) (hj2 : j < M0 + N) :
    ∃ k l : ℕ, Squarefree k ∧ 6 * j + 3 = k + 2 ^ l := by
  have hLW : M0 - 341 + (N + 341) = M0 + N := by omega
  have hcov := coverWin (M0 - 341) (N + 341) Q D I B hBD (by rw [hLW]; exact hI)
  rw [checkWin, withVal_eq, beq_iff_eq] at hc
  generalize smallMask (M0 - 341) (N + 341) Q ||| bigWin (M0 - 341) (N + 341) D Q I = O at hc hcov
  have ht : j - M0 < N := by omega
  have hbit := congrArg (fun x => Nat.testBit x (j - M0)) hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.zero_testBit] at hbit
  rw [decide_eq_true ht, Bool.and_true] at hbit
  obtain ⟨s, l, hs, hsl, hO⟩ := bad6_false O (341 + (j - M0)) (by omega) hbit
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
  have hL : M0 - 341 ≤ pos6 p i := by omega
  have hU : pos6 p i < M0 - 341 + (N + 341) := by omega
  have htrue := hcov p i hp hp2 hp3 hpB hL hU
  have heq : pos6 p i - (M0 - 341) = 341 + (j - M0) - s := by omega
  rw [heq, hO] at htrue
  exact Bool.false_ne_true htrue

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_0 : checkWin 2796203 4194304 1500 14 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_1 : checkWin 6990507 4194304 1500 14 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_2 : checkWin 11184811 4194304 1500 14 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_3 : checkWin 15379115 4194304 1500 14 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_4 : checkWin 19573419 4194304 1500 14 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_5 : checkWin 23767723 4194304 1500 14 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_6 : checkWin 27962027 4194304 1500 14 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_7 : checkWin 32156331 4194304 1500 14 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_8 : checkWin 36350635 4194304 1500 14 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem win_9 : checkWin 40544939 4194304 1500 14 20 = true := by decide +kernel

private theorem solve_h1 : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1.H1 := by
  intro n hn hlo hhi h3
  obtain ⟨r, hr⟩ := hn
  obtain ⟨q, hq⟩ := h3
  have hn6 : n = 6 * (n / 6) + 3 := by omega
  set j := n / 6
  have hjlo : 2796203 ≤ j := by omega
  have hjhi : j < 44739243 := by omega
  rw [hn6]
  by_cases h0 : j < 6990507
  · exact keyWin 2796203 4194304 1500 14 3 16383 win_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j hjlo h0
  · by_cases h1 : j < 11184811
    · exact keyWin 6990507 4194304 1500 14 5 16383 win_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) h1
    · by_cases h2 : j < 15379115
      · exact keyWin 11184811 4194304 1500 14 7 16383 win_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) h2
      · by_cases h3 : j < 19573419
        · exact keyWin 15379115 4194304 1500 14 9 16383 win_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) h3
        · by_cases h4 : j < 23767723
          · exact keyWin 19573419 4194304 1500 14 11 16383 win_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) h4
          · by_cases h5 : j < 27962027
            · exact keyWin 23767723 4194304 1500 14 13 16383 win_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) h5
            · by_cases h6 : j < 32156331
              · exact keyWin 27962027 4194304 1500 14 15 16383 win_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) h6
              · by_cases h7 : j < 36350635
                · exact keyWin 32156331 4194304 1500 14 16 16383 win_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) h7
                · by_cases h8 : j < 40544939
                  · exact keyWin 36350635 4194304 1500 14 18 16383 win_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) h8
                  · exact keyWin 40544939 4194304 1500 14 20 16383 win_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num [pos6]) j (by omega) hjhi

end OMA.E11R2H1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1_H1_R1.H1 :=
  OMA.E11R2H1.solve_h1
