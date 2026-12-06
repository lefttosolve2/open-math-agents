import OMAStatements.S_mo_233946
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Convexity and simplicity of a polygon from its discrete Fourier coefficients

We prove all five parts of `OMA.S_mo_233946.main` for any `n ≥ 3` and `x : ZMod n → ℂ`:
1. Expressing `chordGram (ZMod.dft x) a b c d = star (x b - x a) * (x d - x c)` via DFT
   inversion (`sum_dft_mul_charDiff`).
2. Showing `simpleWalk (·+1) x ↔ gramSimple (ZMod.dft x)` by equating segment
   intersections on `Ico 0 1` with `hitNormal`.
3. Showing `supportsHull (·+1) x ↔ gramSupport (ZMod.dft x)` via affine convexity of
   `convexHull ℝ (Set.range x)`.
4. Showing `supportsHull (·+1) x ↔ psdSupport (ZMod.dft x)` via Plancherel for cyclic
   convolution `freqConv V (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) r)`.
5. Showing `dominatedModes (ZMod.dft x) → simpleConvex x` via the tight bound
   `|sin(k π / n)| ≤ k cos(π / n) sin(π / n)` (`k ≥ 2`) to deduce strictly positive
   edge turns `t_i ∈ (0, π)` summing to `2π`, and hence strict positivity of
   `(star (x (i + 1) - x i) * (x j - x i)).im` for all `j ∉ {i, i + 1}`.
-/

open Complex Real Set Finset

namespace OMA.P_mo_233946

open OMA.S_mo_233946

private lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

private lemma star_mul_self_im (z : ℂ) : (star z * z).im = 0 := by
  rw [star_mul_self_eq, Complex.ofReal_im]

private lemma two_ne_zero_zmod {N : ℕ} (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := by
  intro h
  have hv : ((2 : ℕ) : ZMod N).val = (0 : ZMod N).val := congrArg ZMod.val (by simpa using h)
  rw [ZMod.val_natCast_of_lt (by omega : 2 < N), ZMod.val_zero] at hv
  omega

private lemma one_ne_zero_zmod {N : ℕ} (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  intro h
  have hv : ((1 : ℕ) : ZMod N).val = (0 : ZMod N).val := congrArg ZMod.val (by simpa using h)
  rw [ZMod.val_natCast_of_lt (by omega : 1 < N), ZMod.val_zero] at hv
  omega

private lemma dft_apply_eq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft x k = ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * x j := by
  simp [ZMod.dft_apply, smul_eq_mul]

private lemma stdAddChar_coe_eq {N : ℕ} [NeZero N] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * k / N) := by
  have h1 : (ZMod.stdAddChar (1 : ZMod N)) = Complex.exp (2 * Real.pi * Complex.I / N) := by
    simpa [ZMod.stdAddChar_coe] using (ZMod.stdAddChar_coe (N := N) 1)
  have hk : (k : ZMod N) = k • (1 : ZMod N) := by simp
  rw [hk, AddChar.map_nsmul_eq_pow, h1, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  have hN : (N : ℕ) ≠ 0 := NeZero.ne N
  have hpow : (ZMod.stdAddChar a) ^ N = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hn : ‖ZMod.stdAddChar a‖ ^ N = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).mp hn

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have hnorm : ‖ZMod.stdAddChar a‖ = 1 := norm_stdAddChar a
  have hne : ZMod.stdAddChar a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hmul : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [star_mul_self_eq, hnorm]
    norm_num
  have hinv : ZMod.stdAddChar (-a) * ZMod.stdAddChar a = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ hne (hmul.trans hinv.symm)

private lemma stdAddChar_ne_one_of_ne_zero {N : ℕ} [NeZero N] {a : ZMod N} (ha : a ≠ 0) :
    ZMod.stdAddChar a ≠ 1 := by
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (by
    rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero])
  have hval_lt : a.val < N := ZMod.val_lt a
  have hcoe : (a.val : ZMod N) = a := ZMod.natCast_zmod_val a
  rw [← hcoe, stdAddChar_coe_eq a.val]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / N : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hsplit] at hm
  have him := congrArg Complex.im hm
  have him_lhs : ((((2 * Real.pi * (a.val : ℝ) / N : ℝ) : ℂ) * Complex.I)).im =
      2 * Real.pi * (a.val : ℝ) / N := by
    rw [Complex.mul_im]; simp
  have him_rhs : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
    have hmr : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmr, Complex.mul_im]; simp
  rw [him_lhs, him_rhs] at him
  have hmul : (a.val : ℝ) = (m : ℝ) * N := by
    field_simp [hN0] at him
    linarith
  have hm_eq : (m : ℝ) = (a.val : ℝ) / N := (eq_div_iff hN0).mpr hmul.symm
  have hm_gt0 : (0 : ℝ) < m := by
    rw [hm_eq]
    exact div_pos (Nat.cast_pos.mpr hval_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hm_lt1 : (m : ℝ) < 1 := by
    rw [hm_eq]
    rw [div_lt_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))]
    exact Nat.cast_lt.mpr hval_lt
  have hm_ge1 : 1 ≤ m := Int.cast_pos.mp hm_gt0
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge1
  linarith

private lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ k : ZMod N, ZMod.stdAddChar (a * k) = if a = 0 then (N : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  · rw [if_neg ha]
    have hne : ZMod.stdAddChar a ≠ 1 := stdAddChar_ne_one_of_ne_zero ha
    have hshift : (∑ k : ZMod N, ZMod.stdAddChar (a * k)) * ZMod.stdAddChar a =
        ∑ k : ZMod N, ZMod.stdAddChar (a * k) := by
      rw [Finset.sum_mul]
      have hterm : ∀ k : ZMod N, ZMod.stdAddChar (a * k) * ZMod.stdAddChar a =
          ZMod.stdAddChar (a * (k + 1)) := by
        intro k
        rw [← AddChar.map_add_eq_mul, mul_add, mul_one]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
        (fun k => ZMod.stdAddChar (a * (k + 1))) (fun k => ZMod.stdAddChar (a * k)) (fun _ => rfl)
    have hmul : (∑ k : ZMod N, ZMod.stdAddChar (a * k)) * (ZMod.stdAddChar a - 1) = 0 := by
      rw [mul_sub, mul_one, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private lemma sum_dft_mul_charDiff {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (a b : ZMod N) :
    ∑ k : ZMod N, ZMod.dft x k * charDiff k a b = (N : ℂ) * (x b - x a) := by
  simp_rw [dft_apply_eq, charDiff, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ j : ZMod N, ∑ k : ZMod N, ZMod.stdAddChar (-(j * k)) * x j *
      (ZMod.stdAddChar (k * b) - ZMod.stdAddChar (k * a)) =
      x j * ((if b - j = 0 then (N : ℂ) else 0) - (if a - j = 0 then (N : ℂ) else 0)) := by
    intro j
    have hterm : ∀ k : ZMod N, ZMod.stdAddChar (-(j * k)) * x j *
        (ZMod.stdAddChar (k * b) - ZMod.stdAddChar (k * a)) =
        x j * (ZMod.stdAddChar ((b - j) * k) - ZMod.stdAddChar ((a - j) * k)) := by
      intro k
      have h1 : ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (k * b) =
          ZMod.stdAddChar ((b - j) * k) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      have h2 : ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (k * a) =
          ZMod.stdAddChar ((a - j) * k) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      calc ZMod.stdAddChar (-(j * k)) * x j * (ZMod.stdAddChar (k * b) - ZMod.stdAddChar (k * a))
          = x j * (ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (k * b) -
              ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (k * a)) := by ring
        _ = x j * (ZMod.stdAddChar ((b - j) * k) - ZMod.stdAddChar ((a - j) * k)) := by rw [h1, h2]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_stdAddChar_mul]
  simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
  have hsum_eq : ∀ c : ZMod N, (∑ j : ZMod N, x j * if c - j = 0 then (N : ℂ) else 0) =
      (N : ℂ) * x c := by
    intro c
    have hcond : ∀ j : ZMod N, (x j * if c - j = 0 then (N : ℂ) else 0) =
        if j = c then (N : ℂ) * x c else 0 := by
      intro j
      by_cases hj : j = c
      · subst hj; simp [mul_comm]
      · have hne : c - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
        simp [hj, hne]
    simp [hcond]
  rw [hsum_eq b, hsum_eq a]

private lemma chordGram_dft_eq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (a b c d : ZMod N) :
    chordGram (ZMod.dft x) a b c d = star (x b - x a) * (x d - x c) := by
  unfold chordGram
  have hfac : ∑ k : ZMod N, ∑ l : ZMod N,
      star (ZMod.dft x k) * ZMod.dft x l * star (charDiff k a b) * charDiff l c d =
      star (∑ k : ZMod N, ZMod.dft x k * charDiff k a b) *
      ∑ l : ZMod N, ZMod.dft x l * charDiff l c d := by
    rw [star_sum, Finset.sum_mul]
    congr 1; ext k
    rw [Finset.mul_sum]
    congr 1; ext l
    rw [star_mul']
    ring
  rw [hfac, sum_dft_mul_charDiff, sum_dft_mul_charDiff, star_mul']
  have hstarN : star (N : ℂ) = (N : ℂ) := by simp
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [hstarN]
  field_simp [hN0]

private lemma shadowHit_iff (x k : ℝ) :
    shadowHit x k ↔ ∃ s ∈ Ico (0 : ℝ) 1, x + s * k ∈ Ico (0 : ℝ) 1 := by
  dsimp [shadowHit]
  rcases lt_trichotomy 0 k with hk_pos | hk_zero | hk_neg
  · rw [if_pos hk_pos]
    constructor
    · rintro ⟨hx1, hxk⟩
      by_cases hx0 : 0 ≤ x
      · exact ⟨0, ⟨le_refl 0, by norm_num⟩, by simpa using ⟨hx0, hx1⟩⟩
      · have hxlt : x < 0 := not_le.mp hx0
        refine ⟨-x / k, ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg (by linarith) hk_pos.le
        · rw [div_lt_one hk_pos]; linarith
        · have hk0 : k ≠ 0 := hk_pos.ne'
          have hsum : x + (-x / k) * k = 0 := by field_simp [hk0]; ring
          rw [hsum]
          exact ⟨le_refl 0, by norm_num⟩
    · rintro ⟨s, ⟨hs0, hs1⟩, ⟨hx0, hx1⟩⟩
      have h1 : x ≤ x + s * k := by nlinarith
      have h2 : x + s * k < x + k := by nlinarith
      exact ⟨lt_of_le_of_lt h1 hx1, lt_of_le_of_lt hx0 h2⟩
  · subst hk_zero
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero]
    constructor
    · intro hx; exact ⟨0, ⟨le_refl 0, by norm_num⟩, hx⟩
    · rintro ⟨_, _, hx⟩; exact hx
  · have hnot : ¬ (0 < k) := not_lt.mpr hk_neg.le
    rw [if_neg hnot, if_pos hk_neg]
    constructor
    · rintro ⟨hx0, hxk⟩
      by_cases hx1 : x < 1
      · exact ⟨0, ⟨le_refl 0, by norm_num⟩, by simpa using ⟨hx0, hx1⟩⟩
      · have hxge : 1 ≤ x := not_lt.mp hx1
        let y : ℝ := (max 0 (x + k) + 1) / 2
        have hy0 : 0 < y := by dsimp [y]; linarith [le_max_left (0 : ℝ) (x + k)]
        have hy1 : y < 1 := by dsimp [y]; linarith [max_lt (by norm_num : (0 : ℝ) < 1) hxk]
        have hy_gt : x + k < y := by
          dsimp [y]
          have hle : x + k ≤ max 0 (x + k) := le_max_right 0 (x + k)
          have hlt1 : max 0 (x + k) < 1 := max_lt (by norm_num) hxk
          linarith
        have hy_lt_x : y < x := lt_of_lt_of_le hy1 hxge
        have hk0 : k ≠ 0 := hk_neg.ne
        refine ⟨(y - x) / k, ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg_of_nonpos (by linarith) hk_neg.le
        · rw [div_lt_one_of_neg hk_neg]; linarith
        · have hsum : x + ((y - x) / k) * k = y := by field_simp [hk0]; ring
          rw [hsum]
          exact ⟨hy0.le, hy1⟩
    · rintro ⟨s, ⟨hs0, hs1⟩, ⟨hx0, hx1⟩⟩
      have h1 : x + s * k ≤ x := by nlinarith
      have h2 : x + k < x + s * k := by nlinarith
      exact ⟨le_trans hx0 h1, lt_trans h2 hx1⟩

private lemma hitNormal_iff (A V : ℂ) :
    hitNormal A V ↔ ∃ t ∈ Ico (0 : ℝ) 1, ∃ s ∈ Ico (0 : ℝ) 1, (t : ℂ) = A + (s : ℂ) * V := by
  dsimp [hitNormal]
  by_cases hV : V.im = 0
  · rw [if_pos hV, shadowHit_iff]
    constructor
    · rintro ⟨hA, s, hs, hre⟩
      refine ⟨A.re + s * V.re, hre, s, hs, ?_⟩
      apply Complex.ext
      · simp
      · simp [hA, hV]
    · rintro ⟨t, ht, s, hs, heq⟩
      have him := congrArg Complex.im heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, hV, mul_zero] at him
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      refine ⟨him.symm, s, hs, ?_⟩
      rwa [← hre]
  · rw [if_neg hV]
    constructor
    · rintro ⟨hs, hre⟩
      refine ⟨A.re + (-A.im / V.im) * V.re, hre, -A.im / V.im, hs, ?_⟩
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero]
        field_simp [hV]
        ring
    · rintro ⟨t, ht, s, hs, heq⟩
      have him := congrArg Complex.im heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero] at him
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      have hs_eq : s = -A.im / V.im := by
        field_simp [hV]
        linarith
      subst hs_eq
      refine ⟨hs, ?_⟩
      rwa [← hre]

private lemma simpleWalk_iff_gramSimple {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    simpleWalk (· + 1) x ↔ gramSimple (ZMod.dft x) := by
  dsimp [simpleWalk, gramSimple, simpleFromGram]
  simp_rw [chordGram_dft_eq]
  have hstar_ne : ∀ i : ZMod N, star (x (i + 1) - x i) * (x (i + 1) - x i) ≠ 0 ↔
      x (i + 1) - x i ≠ 0 := by
    intro i
    rw [mul_ne_zero_iff, star_ne_zero, and_self]
  constructor
  · intro hinj
    have hedge : ∀ i : ZMod N, x (i + 1) - x i ≠ 0 := by
      intro i h0
      have heq : edgePoint (x i) (x (i + 1)) 0 = edgePoint (x i) (x (i + 1)) (1 / 2 : ℝ) := by
        simp [edgePoint, h0]
      have hpair : (i, (⟨0, ⟨le_refl 0, by norm_num⟩⟩ : Ico (0 : ℝ) 1)) =
          (i, ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩) := hinj heq
      have hval := congrArg (fun p : ZMod N × Ico (0 : ℝ) 1 => (p.2 : ℝ)) hpair
      norm_num at hval
    refine ⟨fun i => (hstar_ne i).mpr (hedge i), ?_⟩
    intro i j hij hhit
    have hei : x (i + 1) - x i ≠ 0 := hedge i
    have hsi : star (x (i + 1) - x i) ≠ 0 := star_ne_zero.mpr hei
    have hdivA : star (x (i + 1) - x i) * (x j - x i) /
        (star (x (i + 1) - x i) * (x (i + 1) - x i)) =
        (x j - x i) / (x (i + 1) - x i) := by
      field_simp [hei, hsi]
    have hdivV : star (x (i + 1) - x i) * (x (j + 1) - x j) /
        (star (x (i + 1) - x i) * (x (i + 1) - x i)) =
        (x (j + 1) - x j) / (x (i + 1) - x i) := by
      field_simp [hei, hsi]
    rw [hdivA, hdivV, hitNormal_iff] at hhit
    obtain ⟨t, ht, s, hs, heq⟩ := hhit
    have hep : edgePoint (x i) (x (i + 1)) t = edgePoint (x j) (x (j + 1)) s := by
      dsimp [edgePoint]
      have hmul := congrArg (fun w : ℂ => w * (x (i + 1) - x i)) heq
      have hmul' : (t : ℂ) * (x (i + 1) - x i) =
          (x j - x i) + (s : ℂ) * (x (j + 1) - x j) := by
        simpa [add_mul, div_mul_cancel₀ _ hei, mul_assoc] using hmul
      linear_combination hmul'
    have hpair : (i, (⟨t, ht⟩ : Ico (0 : ℝ) 1)) = (j, ⟨s, hs⟩) := hinj hep
    exact hij (congrArg Prod.fst hpair)
  · rintro ⟨hdiag, hnohit⟩ ⟨i, t, ht⟩ ⟨j, s, hs⟩ hep
    have hedge : ∀ k : ZMod N, x (k + 1) - x k ≠ 0 := fun k => (hstar_ne k).mp (hdiag k)
    by_cases hij : i = j
    · subst hij
      dsimp [edgePoint] at hep
      have hmul : ((t : ℝ) : ℂ) * (x (i + 1) - x i) = ((s : ℝ) : ℂ) * (x (i + 1) - x i) := by
        linear_combination hep
      have hts_c : (t : ℂ) = (s : ℂ) := mul_right_cancel₀ (hedge i) hmul
      have hts : t = s := Complex.ofReal_injective hts_c
      subst hts
      rfl
    · exfalso
      apply hnohit i j hij
      have hei : x (i + 1) - x i ≠ 0 := hedge i
      have hsi : star (x (i + 1) - x i) ≠ 0 := star_ne_zero.mpr hei
      have hdivA : star (x (i + 1) - x i) * (x j - x i) /
          (star (x (i + 1) - x i) * (x (i + 1) - x i)) =
          (x j - x i) / (x (i + 1) - x i) := by
        field_simp [hei, hsi]
      have hdivV : star (x (i + 1) - x i) * (x (j + 1) - x j) /
          (star (x (i + 1) - x i) * (x (i + 1) - x i)) =
          (x (j + 1) - x j) / (x (i + 1) - x i) := by
        field_simp [hei, hsi]
      rw [hdivA, hdivV, hitNormal_iff]
      refine ⟨t, ht, s, hs, ?_⟩
      dsimp [edgePoint] at hep
      have hlin : (t : ℂ) * (x (i + 1) - x i) = (x j - x i) + (s : ℂ) * (x (j + 1) - x j) := by
        linear_combination hep
      field_simp [hei]
      linear_combination hlin

private lemma supportsHull_iff_points {ι : Type*} (next : ι → ι) (x : ι → ℂ) :
    supportsHull next x ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i j : ι, 0 ≤ σ * (star (x (next i) - x i) * (x j - x i)).im := by
  constructor
  · rintro ⟨σ, hσ, hhall⟩
    exact ⟨σ, hσ, fun i j => hhall i (x j) (subset_convexHull ℝ (Set.range x) ⟨j, rfl⟩)⟩
  · rintro ⟨σ, hσ, hpt⟩
    refine ⟨σ, hσ, fun i z hz => ?_⟩
    let S : Set ℂ := {w : ℂ | 0 ≤ σ * (star (x (next i) - x i) * (w - x i)).im}
    have hconv : Convex ℝ S := by
      intro u hu v hv a b ha hb hab
      change 0 ≤ σ * (star (x (next i) - x i) * ((a • u + b • v) - x i)).im
      have hsplit : (a • u + b • v) - x i = (a : ℂ) * (u - x i) + (b : ℂ) * (v - x i) := by
        simp only [Complex.real_smul]
        have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc (a : ℂ) * u + (b : ℂ) * v - x i
            = (a : ℂ) * u + (b : ℂ) * v - ((a : ℂ) + (b : ℂ)) * x i := by rw [habc, one_mul]
          _ = (a : ℂ) * (u - x i) + (b : ℂ) * (v - x i) := by ring
      rw [hsplit, mul_add, Complex.add_im]
      have him1 : (star (x (next i) - x i) * ((a : ℂ) * (u - x i))).im =
          a * (star (x (next i) - x i) * (u - x i)).im := by
        rw [mul_left_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero]
      have him2 : (star (x (next i) - x i) * ((b : ℂ) * (v - x i))).im =
          b * (star (x (next i) - x i) * (v - x i)).im := by
        rw [mul_left_comm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero]
      rw [him1, him2]
      have hterm1 : 0 ≤ a * (σ * (star (x (next i) - x i) * (u - x i)).im) := mul_nonneg ha hu
      have hterm2 : 0 ≤ b * (σ * (star (x (next i) - x i) * (v - x i)).im) := mul_nonneg hb hv
      linarith
    have hsub : Set.range x ⊆ S := by
      rintro w ⟨j, rfl⟩
      exact hpt i j
    exact convexHull_min hsub hconv hz

private lemma supportsHull_iff_gramSupport {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    supportsHull (· + 1) x ↔ gramSupport (ZMod.dft x) := by
  rw [supportsHull_iff_points]
  unfold gramSupport
  simp_rw [chordGram_dft_eq]

private lemma edgeSpectrum_dft_eq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (r k : ZMod N) :
    edgeSpectrum ZMod.stdAddChar (ZMod.dft x) r k =
      ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * (x (j + r) - x j) := by
  dsimp [edgeSpectrum]
  rw [dft_apply_eq, sub_mul, Finset.mul_sum, one_mul]
  have h1 : ∑ j : ZMod N, ZMod.stdAddChar (r * k) * (ZMod.stdAddChar (-(j * k)) * x j) =
      ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * x (j + r) := by
    have hterm : ∀ j : ZMod N, ZMod.stdAddChar (r * k) * (ZMod.stdAddChar (-(j * k)) * x j) =
        ZMod.stdAddChar (-((j - r) * k)) * x j := by
      intro j
      rw [← mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2; ring
    simp_rw [hterm]
    have heq := Fintype.sum_equiv (Equiv.addRight r)
      (fun j => ZMod.stdAddChar (-(j * k)) * x (j + r))
      (fun j => ZMod.stdAddChar (-((j - r) * k)) * x j)
      (fun j => by simp [add_sub_cancel_right])
    exact heq.symm
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma turnPSD_sum_eq {N : ℕ} [NeZero N] (x : ZMod N → ℂ) (r : ZMod N) (V : ZMod N → ℂ) :
    (∑ k : ZMod N, star (freqConv V (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) 1) k) *
      freqConv V (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) r) k).im =
      (N : ℝ) * ∑ j : ZMod N, ‖∑ l : ZMod N, V l * ZMod.stdAddChar (j * l)‖ ^ 2 *
        (star (x (j + 1) - x j) * (x (j + r) - x j)).im := by
  let w : ZMod N → ℂ := fun j => ∑ l : ZMod N, V l * ZMod.stdAddChar (j * l)
  have hfreq : ∀ s k : ZMod N, freqConv V (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) s) k =
      ∑ j : ZMod N, w j * ZMod.stdAddChar (-(j * k)) * (x (j + s) - x j) := by
    intro s k
    dsimp [freqConv]
    simp_rw [edgeSpectrum_dft_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : ∀ l : ZMod N, V l * (ZMod.stdAddChar (-(j * (k - l))) * (x (j + s) - x j)) =
        (V l * ZMod.stdAddChar (j * l)) * (ZMod.stdAddChar (-(j * k)) * (x (j + s) - x j)) := by
      intro l
      have hadd : ZMod.stdAddChar (-(j * (k - l))) =
          ZMod.stdAddChar (j * l) * ZMod.stdAddChar (-(j * k)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [hadd]
      ring
    simp_rw [hterm, ← Finset.sum_mul, mul_assoc]
    rfl
  have hsum_c : ∑ k : ZMod N, star (freqConv V (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) 1) k) *
      freqConv V (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) r) k =
      (N : ℂ) * ∑ j : ZMod N, ((‖w j‖ ^ 2 : ℝ) : ℂ) *
        (star (x (j + 1) - x j) * (x (j + r) - x j)) := by
    simp_rw [hfreq]
    have hexpand : ∀ k : ZMod N,
        star (∑ j₁ : ZMod N, w j₁ * ZMod.stdAddChar (-(j₁ * k)) * (x (j₁ + 1) - x j₁)) *
        (∑ j₂ : ZMod N, w j₂ * ZMod.stdAddChar (-(j₂ * k)) * (x (j₂ + r) - x j₂)) =
        ∑ j₁ : ZMod N, ∑ j₂ : ZMod N,
          (star (w j₁) * w j₂ * (star (x (j₁ + 1) - x j₁) * (x (j₂ + r) - x j₂))) *
          ZMod.stdAddChar ((j₁ - j₂) * k) := by
      intro k
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      have hstar1 : star (w j₁ * ZMod.stdAddChar (-(j₁ * k)) * (x (j₁ + 1) - x j₁)) =
          star (w j₁) * ZMod.stdAddChar (j₁ * k) * star (x (j₁ + 1) - x j₁) := by
        rw [star_mul', star_mul', star_stdAddChar, neg_neg]
      have hmul_char : ZMod.stdAddChar (j₁ * k) * ZMod.stdAddChar (-(j₂ * k)) =
          ZMod.stdAddChar ((j₁ - j₂) * k) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [hstar1]
      calc star (w j₁) * ZMod.stdAddChar (j₁ * k) * star (x (j₁ + 1) - x j₁) *
            (w j₂ * ZMod.stdAddChar (-(j₂ * k)) * (x (j₂ + r) - x j₂))
          = (star (w j₁) * w j₂ * (star (x (j₁ + 1) - x j₁) * (x (j₂ + r) - x j₂))) *
              (ZMod.stdAddChar (j₁ * k) * ZMod.stdAddChar (-(j₂ * k))) := by ring
        _ = (star (w j₁) * w j₂ * (star (x (j₁ + 1) - x j₁) * (x (j₂ + r) - x j₂))) *
              ZMod.stdAddChar ((j₁ - j₂) * k) := by rw [hmul_char]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : ∀ j₁ : ZMod N, ∑ k : ZMod N, ∑ j₂ : ZMod N,
        (star (w j₁) * w j₂ * (star (x (j₁ + 1) - x j₁) * (x (j₂ + r) - x j₂))) *
        ZMod.stdAddChar ((j₁ - j₂) * k) =
        ∑ j₂ : ZMod N, (star (w j₁) * w j₂ * (star (x (j₁ + 1) - x j₁) * (x (j₂ + r) - x j₂))) *
          if j₁ - j₂ = 0 then (N : ℂ) else 0 := by
      intro j₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [← Finset.mul_sum, sum_stdAddChar_mul]
    simp_rw [hswap]
    have hdiag : ∀ j₁ : ZMod N, (∑ j₂ : ZMod N,
        (star (w j₁) * w j₂ * (star (x (j₁ + 1) - x j₁) * (x (j₂ + r) - x j₂))) *
          if j₁ - j₂ = 0 then (N : ℂ) else 0) =
        (N : ℂ) * (((‖w j₁‖ ^ 2 : ℝ) : ℂ) * (star (x (j₁ + 1) - x j₁) * (x (j₁ + r) - x j₁))) := by
      intro j₁
      have hcond : ∀ j₂ : ZMod N,
          (star (w j₁) * w j₂ * (star (x (j₁ + 1) - x j₁) * (x (j₂ + r) - x j₂))) *
            (if j₁ - j₂ = 0 then (N : ℂ) else 0) =
          if j₂ = j₁ then
            (N : ℂ) * (((‖w j₁‖ ^ 2 : ℝ) : ℂ) * (star (x (j₁ + 1) - x j₁) * (x (j₁ + r) - x j₁)))
          else 0 := by
        intro j₂
        by_cases hij : j₂ = j₁
        · subst hij
          rw [if_pos (sub_self j₂), if_pos rfl]
          have hw : star (w j₂) * w j₂ = ((‖w j₂‖ ^ 2 : ℝ) : ℂ) := star_mul_self_eq (w j₂)
          rw [← hw]
          ring
        · have hne : j₁ - j₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
          simp [hij, hne]
      simp_rw [hcond]
      simp
    simp_rw [hdiag]
    rw [← Finset.mul_sum]
  rw [hsum_c]
  have him_N : ∀ z : ℂ, ((N : ℂ) * z).im = (N : ℝ) * z.im := by
    intro z
    have hNat : (N : ℂ) = ((N : ℝ) : ℂ) := by simp
    rw [hNat, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [him_N, Complex.im_sum, Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have him_norm : (((‖w j‖ ^ 2 : ℝ) : ℂ) * (star (x (j + 1) - x j) * (x (j + r) - x j))).im =
      ‖w j‖ ^ 2 * (star (x (j + 1) - x j) * (x (j + r) - x j)).im := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [him_norm, ← mul_assoc]

private lemma supportsHull_iff_psdSupport {N : ℕ} [NeZero N] (x : ZMod N → ℂ) :
    supportsHull (· + 1) x ↔ psdSupport (ZMod.dft x) := by
  rw [supportsHull_iff_points]
  unfold psdSupport turnPSD
  constructor
  · rintro ⟨σ, hσ, hpt⟩
    refine ⟨σ, hσ, fun r V => ?_⟩
    rw [turnPSD_sum_eq x r V]
    have hterm : ∀ j : ZMod N, 0 ≤ σ * (‖∑ l : ZMod N, V l * ZMod.stdAddChar (j * l)‖ ^ 2 *
        (star (x (j + 1) - x j) * (x (j + r) - x j)).im) := by
      intro j
      calc 0 ≤ ‖∑ l : ZMod N, V l * ZMod.stdAddChar (j * l)‖ ^ 2 *
              (σ * (star (x (j + 1) - x j) * (x (j + r) - x j)).im) :=
            mul_nonneg (sq_nonneg _) (hpt j (j + r))
        _ = σ * (‖∑ l : ZMod N, V l * ZMod.stdAddChar (j * l)‖ ^ 2 *
              (star (x (j + 1) - x j) * (x (j + r) - x j)).im) := by ring
    have hsum_nonneg : 0 ≤ ∑ j : ZMod N, ‖∑ l : ZMod N, V l * ZMod.stdAddChar (j * l)‖ ^ 2 *
        (σ * (star (x (j + 1) - x j) * (x (j + r) - x j)).im) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hpt j (j + r))
    have hmul_eq : σ * ((N : ℝ) * ∑ j : ZMod N, ‖∑ l : ZMod N, V l * ZMod.stdAddChar (j * l)‖ ^ 2 *
        (star (x (j + 1) - x j) * (x (j + r) - x j)).im) =
        (N : ℝ) * ∑ j : ZMod N, ‖∑ l : ZMod N, V l * ZMod.stdAddChar (j * l)‖ ^ 2 *
          (σ * (star (x (j + 1) - x j) * (x (j + r) - x j)).im) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul_eq]
    exact mul_nonneg (Nat.cast_nonneg N) hsum_nonneg
  · rintro ⟨σ, hσ, hpsd⟩
    refine ⟨σ, hσ, fun i j => ?_⟩
    let r : ZMod N := j - i
    let V : ZMod N → ℂ := fun l => ZMod.stdAddChar (-(i * l))
    have hpsd_ir := hpsd r V
    rw [turnPSD_sum_eq x r V] at hpsd_ir
    have hw : ∀ m : ZMod N, ∑ l : ZMod N, V l * ZMod.stdAddChar (m * l) =
        if m = i then (N : ℂ) else 0 := by
      intro m
      have hterm : ∀ l : ZMod N, V l * ZMod.stdAddChar (m * l) = ZMod.stdAddChar ((m - i) * l) := by
        intro l
        dsimp [V]
        rw [← AddChar.map_add_eq_mul]
        congr 1; ring
      simp_rw [hterm, sum_stdAddChar_mul]
      by_cases hm : m = i
      · subst hm; simp
      · have hne : m - i ≠ 0 := sub_ne_zero.mpr hm
        simp [hm, hne]
    have hsum_single : ∑ m : ZMod N, ‖∑ l : ZMod N, V l * ZMod.stdAddChar (m * l)‖ ^ 2 *
        (star (x (m + 1) - x m) * (x (m + r) - x m)).im =
        (N : ℝ) ^ 2 * (star (x (i + 1) - x i) * (x j - x i)).im := by
      have hcond : ∀ m : ZMod N, ‖∑ l : ZMod N, V l * ZMod.stdAddChar (m * l)‖ ^ 2 *
          (star (x (m + 1) - x m) * (x (m + r) - x m)).im =
          if m = i then (N : ℝ) ^ 2 * (star (x (i + 1) - x i) * (x j - x i)).im else 0 := by
        intro m
        rw [hw m]
        by_cases hm : m = i
        · subst hm
          have hmr : m + r = j := by dsimp [r]; ring
          simp [hmr]
        · simp [hm]
      simp_rw [hcond]
      simp
    rw [hsum_single] at hpsd_ir
    have hNpos : (0 : ℝ) < (N : ℝ) ^ 3 := by
      exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) 3
    have heq_mul : σ * ((N : ℝ) * ((N : ℝ) ^ 2 * (star (x (i + 1) - x i) * (x j - x i)).im)) =
        (N : ℝ) ^ 3 * (σ * (star (x (i + 1) - x i) * (x j - x i)).im) := by ring
    rw [heq_mul] at hpsd_ir
    exact nonneg_of_mul_nonneg_right hpsd_ir hNpos

private lemma sin_mul_le_mul_cos_sin {θ : ℝ} (hc0 : 1 / 2 ≤ Real.cos θ) (hs0 : 0 ≤ Real.sin θ) :
    ∀ k : ℕ, 2 ≤ k → |Real.sin (k * θ)| ≤ k * Real.cos θ * Real.sin θ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h2 : Real.sin ((2 : ℕ) * θ) = 2 * Real.sin θ * Real.cos θ := by
      push_cast
      exact Real.sin_two_mul θ
    rw [h2, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hs0,
      abs_of_nonneg (by linarith)]
    push_cast; ring_nf; rfl
  | succ k hk ih =>
    have hadd : Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
        Real.sin (k * θ) * Real.cos θ + Real.cos (k * θ) * Real.sin θ := by
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    have hle1 : |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤
        |Real.sin (k * θ)| * Real.cos θ + |Real.cos (k * θ)| * Real.sin θ := by
      rw [hadd]
      calc |Real.sin (k * θ) * Real.cos θ + Real.cos (k * θ) * Real.sin θ|
          ≤ |Real.sin (k * θ) * Real.cos θ| + |Real.cos (k * θ) * Real.sin θ| := abs_add_le _ _
        _ = |Real.sin (k * θ)| * Real.cos θ + |Real.cos (k * θ)| * Real.sin θ := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.cos θ),
              abs_of_nonneg hs0]
    have hle2 : |Real.sin (k * θ)| * Real.cos θ + |Real.cos (k * θ)| * Real.sin θ ≤
        ((k : ℝ) * Real.cos θ ^ 2 + 1) * Real.sin θ := by
      have hc1 : |Real.cos (k * θ)| ≤ 1 := Real.abs_cos_le_one _
      have ha : |Real.sin (k * θ)| * Real.cos θ ≤ (k * Real.cos θ * Real.sin θ) * Real.cos θ :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hb : |Real.cos (k * θ)| * Real.sin θ ≤ 1 * Real.sin θ :=
        mul_le_mul_of_nonneg_right hc1 hs0
      linarith
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hpoly : (k : ℝ) * Real.cos θ ^ 2 + 1 ≤ ((k + 1 : ℕ) : ℝ) * Real.cos θ := by
      rw [Nat.cast_succ]
      have hfac : ((k : ℝ) + 1) * Real.cos θ - ((k : ℝ) * Real.cos θ ^ 2 + 1) =
          ((k : ℝ) * Real.cos θ - 1) * (1 - Real.cos θ) := by ring
      have h1 : 0 ≤ (k : ℝ) * Real.cos θ - 1 := by nlinarith
      have h2 : 0 ≤ 1 - Real.cos θ := by linarith
      linarith [mul_nonneg h1 h2]
    exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_right hpoly hs0))

private lemma norm_exp_sub_one (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have hre : (Complex.exp ((x : ℂ) * Complex.I) - 1).re = Real.cos x - 1 := by
    rw [Complex.sub_re, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re]
  have him : (Complex.exp ((x : ℂ) * Complex.I) - 1).im = Real.sin x := by
    rw [Complex.sub_im, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add, Complex.one_im,
      sub_zero]
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have hx : 2 * (x / 2) = x := by ring
    rw [hx] at h
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, hcos]
    have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      have h := Real.sin_two_mul (x / 2)
      have hx : 2 * (x / 2) = x := by ring
      rwa [hx] at h
    rw [hsin]
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    have habs : |Real.sin (x / 2)| ^ 2 = Real.sin (x / 2) ^ 2 := sq_abs _
    nlinarith [habs, hsc]
  have h1 : 0 ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (x / 2)| := by positivity
  nlinarith [hsq, h1, h2]

private lemma eq_norm_mul_exp_arctan {z : ℂ} (hz : 0 < z.re) :
    z = (‖z‖ : ℂ) * Complex.exp ((Real.arctan (z.im / z.re) : ℂ) * Complex.I) := by
  have hnorm_pos : 0 < ‖z‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0, Complex.zero_re] at hz
    exact lt_irrefl 0 hz
  have hsqrt : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
    have hnormSq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have heq : 1 + (z.im / z.re) ^ 2 = (‖z‖ / z.re) ^ 2 := by
      field_simp [hz.ne']
      linarith
    rw [heq, Real.sqrt_sq (div_nonneg hnorm_pos.le hz.le)]
  have hcos : Real.cos (Real.arctan (z.im / z.re)) = z.re / ‖z‖ := by
    rw [Real.cos_arctan, hsqrt]
    field_simp [hz.ne', hnorm_pos.ne']
  have hsin : Real.sin (Real.arctan (z.im / z.re)) = z.im / ‖z‖ := by
    rw [Real.sin_arctan, hsqrt]
    field_simp [hz.ne', hnorm_pos.ne']
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, hcos]
    field_simp [hnorm_pos.ne']
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero, hsin]
    field_simp [hnorm_pos.ne']

private lemma pos_lt_pi_of_sin_pos {t : ℝ} (ht1 : -Real.pi < t) (ht2 : t < 2 * Real.pi)
    (hsin : 0 < Real.sin t) : 0 < t ∧ t < Real.pi := by
  constructor
  · by_contra hle
    have ht0 : t ≤ 0 := not_lt.mp hle
    have hs : 0 ≤ Real.sin (-t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hs
    linarith
  · by_contra hle
    have htpi : Real.pi ≤ t := not_lt.mp hle
    have hs : 0 ≤ Real.sin (t - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hs
    linarith

private lemma dominatedModes_turns_pos {N : ℕ} [NeZero N] (hN : 3 ≤ N) (x : ZMod N → ℂ)
    (hdom : dominatedModes (ZMod.dft x)) :
    ∀ i j : ZMod N, j ≠ i → j ≠ i + 1 →
      0 < (star (x (i + 1) - x i) * (x j - x i)).im := by
  let X : ZMod N → ℂ := ZMod.dft x
  let S : Finset ℕ := (Finset.range N).filter (fun k => 2 ≤ k)
  let c : ZMod N → ℂ := fun k => (N : ℂ)⁻¹ * X k
  let ω : ℂ := ZMod.stdAddChar (1 : ZMod N)
  let θ : ℝ := Real.pi / N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hω_exp : ω = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    dsimp [ω, θ]
    rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) from Nat.cast_one.symm, stdAddChar_coe_eq]
    congr 1
    push_cast
    ring
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hN_pos
  have hθ_le : θ ≤ Real.pi / 3 := by
    dsimp [θ]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hN)
  have hpi3_le : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi3_lt : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  have hcos_ge : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le hpi3_le hθ_le
  have hcos_lt : Real.cos θ < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (hθ_le.trans hpi3_le) hθ_pos
    simpa using hlt
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_le.trans_lt hpi3_lt)
  have hω_sub_one : ‖ω - 1‖ = 2 * Real.sin θ := by
    rw [hω_exp, norm_exp_sub_one (2 * θ)]
    have h2 : (2 * θ) / 2 = θ := by ring
    rw [h2, abs_of_nonneg hsin_pos.le]
  have hω_sub_one_pos : 0 < ‖ω - 1‖ := by rw [hω_sub_one]; linarith
  have hω_pow_sub_one : ∀ k : ℕ, ‖ω ^ k - 1‖ = 2 * |Real.sin (k * θ)| := by
    intro k
    rw [hω_exp, ← Complex.exp_nat_mul]
    have hexp : (k : ℂ) * ((2 * θ : ℝ) * Complex.I) = (((k : ℝ) * (2 * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, norm_exp_sub_one]
    congr 2; ring
  have hω_im : ω.im = ‖ω - 1‖ * Real.cos θ := by
    rw [hω_sub_one, hω_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
    rw [Real.sin_two_mul θ]
  have hω_pow_coe : ∀ k : ℕ, ω ^ k = ZMod.stdAddChar (k : ZMod N) := by
    intro k
    have hk : (k : ZMod N) = k • (1 : ZMod N) := by simp
    rw [hk, AddChar.map_nsmul_eq_pow]
  have hinv_x : ∀ j : ZMod N, x j = ∑ k : ZMod N, c k * ZMod.stdAddChar (j * k) := by
    intro j
    have heq : (N : ℂ) * x j = ∑ k : ZMod N, X k * ZMod.stdAddChar (j * k) := by
      have hsum : ∑ k : ZMod N, X k * ZMod.stdAddChar (j * k) =
          ∑ m : ZMod N, x m * ∑ k : ZMod N, ZMod.stdAddChar ((j - m) * k) := by
        simp_rw [X, dft_apply_eq, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hch : ZMod.stdAddChar (-(m * k)) * ZMod.stdAddChar (j * k) =
            ZMod.stdAddChar ((j - m) * k) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1; ring
        rw [mul_right_comm, hch, mul_comm]
      rw [hsum]
      simp_rw [sum_stdAddChar_mul]
      have hcond : ∀ m : ZMod N, (x m * if j - m = 0 then (N : ℂ) else 0) =
          if m = j then (N : ℂ) * x j else 0 := by
        intro m
        by_cases hmj : m = j
        · subst hmj; simp [mul_comm]
        · have hne : j - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmj)
          simp [hmj, hne]
      simp [hcond]
    have heq' := congrArg (fun z : ℂ => (N : ℂ)⁻¹ * z) heq
    rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul, Finset.mul_sum] at heq'
    simpa [c, mul_assoc] using heq'
  let e : ZMod N → ℂ := fun i => x (i + 1) - x i
  have he_sum : ∀ i : ZMod N, e i =
      ∑ k ∈ Finset.range N, c (k : ZMod N) * ZMod.stdAddChar (i * (k : ZMod N)) * (ω ^ k - 1) := by
    intro i
    dsimp [e]
    rw [hinv_x (i + 1), hinv_x i, ← Finset.sum_sub_distrib]
    have hnat : (∑ k : ZMod N, (c k * ZMod.stdAddChar ((i + 1) * k) - c k * ZMod.stdAddChar (i * k))) =
        ∑ k ∈ Finset.range N, (c (k : ZMod N) * ZMod.stdAddChar ((i + 1) * (k : ZMod N)) -
          c (k : ZMod N) * ZMod.stdAddChar (i * (k : ZMod N))) := by
      symm
      refine Finset.sum_bij (fun k (_ : k ∈ Finset.range N) => (k : ZMod N))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          rw [Finset.mem_range] at ha hb
          have ha' : ((a : ZMod N).val) = a := ZMod.val_natCast_of_lt ha
          have hb' : ((b : ZMod N).val) = b := ZMod.val_natCast_of_lt hb
          rw [← ha', ← hb', hab])
        (fun b _ => ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩)
        (fun _ _ => rfl)
    rw [hnat]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hadd : ZMod.stdAddChar ((i + 1) * (k : ZMod N)) =
        ZMod.stdAddChar (i * (k : ZMod N)) * ω ^ k := by
      rw [hω_pow_coe k, ← AddChar.map_add_eq_mul]
      congr 1; ring
    rw [hadd]
    ring
  have hsplit_range : ∀ f : ℕ → ℂ,
      ∑ k ∈ Finset.range N, f k = f 0 + f 1 + ∑ k ∈ S, f k := by
    intro f
    have hN3 : 1 < N := by omega
    rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr (by omega : 0 < N))]
    have hmem1 : 1 ∈ (Finset.range N).erase 0 :=
      Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_range.mpr hN3⟩
    rw [← Finset.add_sum_erase _ f hmem1, ← add_assoc]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, S, Finset.mem_filter]
    omega
  let e0 : ZMod N → ℂ := fun i => c 1 * ZMod.stdAddChar i * (ω - 1)
  let rem : ZMod N → ℂ := fun i =>
    ∑ k ∈ S, c (k : ZMod N) * ZMod.stdAddChar (i * (k : ZMod N)) * (ω ^ k - 1)
  let δ : ZMod N → ℂ := fun i =>
    ∑ k ∈ S, c (k : ZMod N) * ZMod.stdAddChar (i * (k : ZMod N)) * (ω ^ k - 1) * (ω ^ k - ω)
  have he_decomp : ∀ i : ZMod N, e i = e0 i + rem i := by
    intro i
    rw [he_sum, hsplit_range]
    simp [e0, rem, pow_zero, pow_one]
  have he_step : ∀ i : ZMod N, e (i + 1) = ω * e i + δ i := by
    intro i
    rw [he_decomp (i + 1), he_decomp i]
    have he0_step : e0 (i + 1) = ω * e0 i := by
      dsimp [e0]
      have hadd : ZMod.stdAddChar (i + 1) = ZMod.stdAddChar i * ω := by
        rw [AddChar.map_add_eq_mul]
      rw [hadd]; ring
    have hrem_step : rem (i + 1) - ω * rem i = δ i := by
      dsimp [rem, δ]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hadd : ZMod.stdAddChar ((i + 1) * (k : ZMod N)) =
          ZMod.stdAddChar (i * (k : ZMod N)) * ω ^ k := by
        rw [hω_pow_coe k, ← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [hadd]; ring
    linear_combination he0_step + hrem_step
  have hdom_c : ∑ k ∈ S, (k : ℝ) ^ 2 * ‖c (k : ZMod N)‖ < ‖c 1‖ := by
    have hdom' : (∑ k ∈ S, (k : ℝ) ^ 2 * ‖X (k : ZMod N)‖) < ‖X 1‖ := hdom
    have hdiv := div_lt_div_of_pos_right hdom' hN_pos
    have hc_norm : ∀ a : ZMod N, ‖c a‖ = ‖X a‖ / N := by
      intro a
      dsimp [c]
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    rw [Finset.sum_div] at hdiv
    simp_rw [hc_norm]
    calc ∑ k ∈ S, (k : ℝ) ^ 2 * (‖X (k : ZMod N)‖ / N)
        = ∑ k ∈ S, (k : ℝ) ^ 2 * ‖X (k : ZMod N)‖ / N := by
          refine Finset.sum_congr rfl fun k _ => by ring
      _ < ‖X 1‖ / N := hdiv
  have hm_bound : ∀ k ∈ S, ‖ω ^ k - 1‖ ≤ (k : ℝ) * Real.cos θ * ‖ω - 1‖ := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [hω_pow_sub_one, hω_sub_one]
    have hsin := sin_mul_le_mul_cos_sin hcos_ge hsin_pos.le k hk.2
    linarith
  have hrem_bound : ∀ i : ZMod N, ‖rem i‖ ≤ ‖ω - 1‖ * ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖ := by
    intro i
    dsimp [rem]
    calc ‖∑ k ∈ S, c (k : ZMod N) * ZMod.stdAddChar (i * (k : ZMod N)) * (ω ^ k - 1)‖
        ≤ ∑ k ∈ S, ‖c (k : ZMod N) * ZMod.stdAddChar (i * (k : ZMod N)) * (ω ^ k - 1)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ S, ‖c (k : ZMod N)‖ * ‖ω ^ k - 1‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, norm_stdAddChar, mul_one]
      _ ≤ ∑ k ∈ S, ‖c (k : ZMod N)‖ * ((k : ℝ) * Real.cos θ * ‖ω - 1‖) := by
          refine Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hm_bound k hk) (norm_nonneg _)
      _ = ‖ω - 1‖ * ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  have hδ_bound : ∀ i : ZMod N, ‖δ i‖ ≤
      ‖ω - 1‖ ^ 2 * Real.cos θ *
        ∑ k ∈ S, ((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) * ‖c (k : ZMod N)‖ := by
    intro i
    dsimp [δ]
    have hterm_le : ∀ k ∈ S, ‖c (k : ZMod N)‖ * ‖ω ^ k - 1‖ * ‖ω ^ k - ω‖ ≤
        ‖ω - 1‖ ^ 2 * Real.cos θ * (((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) * ‖c (k : ZMod N)‖) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have hdiff_ω : ‖ω ^ k - ω‖ = ‖ω ^ (k - 1) - 1‖ := by
        have hk1 : k = (k - 1) + 1 := by omega
        calc ‖ω ^ k - ω‖ = ‖ω * (ω ^ (k - 1) - 1)‖ := by
              congr 1
              conv_lhs => rw [hk1, pow_succ']
              ring
          _ = ‖ω‖ * ‖ω ^ (k - 1) - 1‖ := norm_mul _ _
          _ = ‖ω ^ (k - 1) - 1‖ := by rw [show ω = ZMod.stdAddChar 1 from rfl, norm_stdAddChar, one_mul]
      have hmn : ‖ω ^ k - 1‖ * ‖ω ^ k - ω‖ ≤
          ‖ω - 1‖ ^ 2 * Real.cos θ * ((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) := by
        by_cases hk_eq2 : k = 2
        · subst hk_eq2
          have hm2 : ‖ω ^ 2 - 1‖ ≤ 2 * Real.cos θ * ‖ω - 1‖ := hm_bound 2 hk
          have hn2 : ‖ω ^ 2 - ω‖ = ‖ω - 1‖ := by simp [hdiff_ω]
          rw [hn2]
          calc ‖ω ^ 2 - 1‖ * ‖ω - 1‖
              ≤ (2 * Real.cos θ * ‖ω - 1‖) * ‖ω - 1‖ := mul_le_mul_of_nonneg_right hm2 hω_sub_one_pos.le
            _ = ‖ω - 1‖ ^ 2 * Real.cos θ * 2 := by ring
            _ ≤ ‖ω - 1‖ ^ 2 * Real.cos θ * (((2 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) * Real.cos θ) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                push_cast; linarith [hcos_lt]
        · have hk3 : 3 ≤ k := by omega
          have hm := hm_bound k hk
          have hn : ‖ω ^ k - ω‖ ≤ ((k - 1 : ℕ) : ℝ) * Real.cos θ * ‖ω - 1‖ := by
            rw [hdiff_ω, hω_pow_sub_one, hω_sub_one]
            have hsin := sin_mul_le_mul_cos_sin hcos_ge hsin_pos.le (k - 1) (by omega)
            linarith
          have hcos_pos : 0 ≤ Real.cos θ := by linarith
          calc ‖ω ^ k - 1‖ * ‖ω ^ k - ω‖
              ≤ ((k : ℝ) * Real.cos θ * ‖ω - 1‖) * (((k - 1 : ℕ) : ℝ) * Real.cos θ * ‖ω - 1‖) :=
                mul_le_mul hm hn (norm_nonneg _) (by positivity)
            _ = ‖ω - 1‖ ^ 2 * Real.cos θ * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.cos θ)) := by ring
            _ = ‖ω - 1‖ ^ 2 * Real.cos θ * (((k : ℝ) ^ 2 - (k : ℝ)) * Real.cos θ) := by
                have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega)]; norm_num
                rw [hcast]; ring
            _ ≤ ‖ω - 1‖ ^ 2 * Real.cos θ * ((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hk_sq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
                nlinarith [hcos_lt]
      calc ‖c (k : ZMod N)‖ * ‖ω ^ k - 1‖ * ‖ω ^ k - ω‖
          = ‖c (k : ZMod N)‖ * (‖ω ^ k - 1‖ * ‖ω ^ k - ω‖) := by ring
        _ ≤ ‖c (k : ZMod N)‖ * (‖ω - 1‖ ^ 2 * Real.cos θ * ((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ)) :=
            mul_le_mul_of_nonneg_left hmn (norm_nonneg _)
        _ = ‖ω - 1‖ ^ 2 * Real.cos θ * (((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) * ‖c (k : ZMod N)‖) := by ring
    calc ‖δ i‖ ≤ ∑ k ∈ S, ‖c (k : ZMod N) * ZMod.stdAddChar (i * (k : ZMod N)) * (ω ^ k - 1) * (ω ^ k - ω)‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ S, ‖c (k : ZMod N)‖ * ‖ω ^ k - 1‖ * ‖ω ^ k - ω‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_stdAddChar, mul_one]
      _ ≤ ∑ k ∈ S, ‖ω - 1‖ ^ 2 * Real.cos θ *
            (((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) * ‖c (k : ZMod N)‖) :=
          Finset.sum_le_sum hterm_le
      _ = ‖ω - 1‖ ^ 2 * Real.cos θ *
            ∑ k ∈ S, ((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) * ‖c (k : ZMod N)‖ := by
          rw [← Finset.mul_sum]
  have he0_norm : ∀ i : ZMod N, ‖e0 i‖ = ‖ω - 1‖ * ‖c 1‖ := by
    intro i
    dsimp [e0]
    rw [norm_mul, norm_mul, norm_stdAddChar, mul_one, mul_comm]
  have hsum_rem_lt : ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖ < ‖c 1‖ := by
    have hle : ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖ ≤
        ∑ k ∈ S, (k : ℝ) ^ 2 * ‖c (k : ZMod N)‖ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_filter.mp hk).2
      have h1 : (k : ℝ) * Real.cos θ ≤ (k : ℝ) ^ 2 := by nlinarith [hcos_lt]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    exact hle.trans_lt hdom_c
  have he_norm_lower : ∀ i : ZMod N,
      ‖ω - 1‖ * (‖c 1‖ - ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖) ≤ ‖e i‖ := by
    intro i
    rw [he_decomp]
    have htri := norm_sub_le_norm_add (e0 i) (rem i)
    have hrev : ‖e0 i‖ - ‖rem i‖ ≤ ‖e0 i + rem i‖ := by
      have h := norm_le_norm_add_norm_sub (e0 i + rem i) (rem i)
      simp only [add_sub_cancel_right] at h
      linarith
    have hr := hrem_bound i
    rw [he0_norm] at hrev
    linarith
  have he_ne_zero : ∀ i : ZMod N, e i ≠ 0 := by
    intro i h0
    have hpos : 0 < ‖ω - 1‖ * (‖c 1‖ - ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖) :=
      mul_pos hω_sub_one_pos (sub_pos.mpr hsum_rem_lt)
    have hle := he_norm_lower i
    rw [h0, norm_zero] at hle
    linarith
  have hz_re_pos : ∀ i : ZMod N, 0 < (e i / e0 i).re := by
    intro i
    have he0_ne : e0 i ≠ 0 := by
      intro h0
      have hn := he0_norm i
      rw [h0, norm_zero] at hn
      have hc1_pos : 0 < ‖c 1‖ := lt_of_le_of_lt (Finset.sum_nonneg fun k _ => by positivity) hdom_c
      linarith [mul_pos hω_sub_one_pos hc1_pos]
    have hmul : (star (e0 i) * e i).re = ‖e0 i‖ ^ 2 * (e i / e0 i).re := by
      have hstar : star (e0 i) * e i = ((‖e0 i‖ ^ 2 : ℝ) : ℂ) * (e i / e0 i) := by
        calc star (e0 i) * e i = (star (e0 i) * e0 i) * (e i / e0 i) := by field_simp [he0_ne]
          _ = ((‖e0 i‖ ^ 2 : ℝ) : ℂ) * (e i / e0 i) := by rw [star_mul_self_eq]
      rw [hstar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre_pos : 0 < (star (e0 i) * e i).re := by
      rw [he_decomp, mul_add, Complex.add_re]
      have h1 : (star (e0 i) * e0 i).re = ‖e0 i‖ ^ 2 := by
        rw [star_mul_self_eq, Complex.ofReal_re]
      have h2 : |(star (e0 i) * rem i).re| ≤ ‖e0 i‖ * ‖rem i‖ := by
        calc |(star (e0 i) * rem i).re| ≤ ‖star (e0 i) * rem i‖ := Complex.abs_re_le_norm _
          _ = ‖e0 i‖ * ‖rem i‖ := by rw [norm_mul, norm_star]
      have hlt : ‖rem i‖ < ‖e0 i‖ := by
        rw [he0_norm]
        exact (hrem_bound i).trans_lt (mul_lt_mul_of_pos_left hsum_rem_lt hω_sub_one_pos)
      have he0_pos : 0 < ‖e0 i‖ := by
        rw [he0_norm]
        exact mul_pos hω_sub_one_pos
          (lt_of_le_of_lt (Finset.sum_nonneg fun k _ => by positivity) hdom_c)
      have hgt : ‖e0 i‖ * ‖rem i‖ < ‖e0 i‖ ^ 2 := by nlinarith
      linarith [(abs_le.mp h2).1]
    rw [hmul] at hre_pos
    exact pos_of_mul_pos_right hre_pos (sq_nonneg _)
  have hturn_step_pos : ∀ i : ZMod N, 0 < (star (e i) * e (i + 1)).im := by
    intro i
    rw [he_step, mul_add, Complex.add_im]
    have hmain : (star (e i) * (ω * e i)).im = ‖e i‖ ^ 2 * ω.im := by
      have heq : star (e i) * (ω * e i) = ((‖e i‖ ^ 2 : ℝ) : ℂ) * ω := by
        calc star (e i) * (ω * e i) = (star (e i) * e i) * ω := by ring
          _ = ((‖e i‖ ^ 2 : ℝ) : ℂ) * ω := by rw [star_mul_self_eq]
      rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hrem : |(star (e i) * δ i).im| ≤ ‖e i‖ * ‖δ i‖ := by
      calc |(star (e i) * δ i).im| ≤ ‖star (e i) * δ i‖ := Complex.abs_im_le_norm _
        _ = ‖e i‖ * ‖δ i‖ := by rw [norm_mul, norm_star]
    have hgap : ‖δ i‖ < ‖e i‖ * ω.im := by
      rw [hω_im]
      have h1 : ‖δ i‖ ≤ ‖ω - 1‖ ^ 2 * Real.cos θ *
          ∑ k ∈ S, ((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) * ‖c (k : ZMod N)‖ := hδ_bound i
      have h2 : ‖ω - 1‖ ^ 2 * Real.cos θ * (‖c 1‖ - ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖) ≤
          ‖e i‖ * (‖ω - 1‖ * Real.cos θ) := by
        have he := he_norm_lower i
        have hc : 0 ≤ ‖ω - 1‖ * Real.cos θ := mul_nonneg hω_sub_one_pos.le (by linarith)
        have hm := mul_le_mul_of_nonneg_right he hc
        linarith
      have hlt_diff : ∑ k ∈ S, ((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) * ‖c (k : ZMod N)‖ <
          ‖c 1‖ - ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖ := by
        have hsum_eq : ∑ k ∈ S, ((k : ℝ) ^ 2 - (k : ℝ) * Real.cos θ) * ‖c (k : ZMod N)‖ =
            (∑ k ∈ S, (k : ℝ) ^ 2 * ‖c (k : ZMod N)‖) -
            ∑ k ∈ S, (k : ℝ) * Real.cos θ * ‖c (k : ZMod N)‖ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith [hdom_c]
      have hcos_pos : 0 < Real.cos θ := by linarith
      have hmul_lt := mul_lt_mul_of_pos_left hlt_diff (mul_pos (sq_pos_of_pos hω_sub_one_pos) hcos_pos)
      exact h1.trans_lt (hmul_lt.trans_le h2)
    have hei_pos : 0 < ‖e i‖ := norm_pos_iff.mpr (he_ne_zero i)
    have hmul_gap : ‖e i‖ * ‖δ i‖ < ‖e i‖ ^ 2 * ω.im := by nlinarith
    linarith [(abs_le.mp hrem).1]
  let z : ZMod N → ℂ := fun i => e i / e0 i
  let α : ZMod N → ℝ := fun i => Real.arctan ((z i).im / (z i).re)
  let t : ZMod N → ℝ := fun i => 2 * θ + α (i + 1) - α i
  have hα_range : ∀ i : ZMod N, -Real.pi / 2 < α i ∧ α i < Real.pi / 2 := fun i =>
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((z i).im / (z i).re)], Real.arctan_lt_pi_div_two _⟩
  have hz_eq : ∀ i : ZMod N, z i = (‖z i‖ : ℂ) * Complex.exp ((α i : ℂ) * Complex.I) :=
    fun i => eq_norm_mul_exp_arctan (hz_re_pos i)
  have he_ratio : ∀ i : ZMod N, e (i + 1) / e i =
      ((‖z (i + 1)‖ / ‖z i‖ : ℝ) : ℂ) * Complex.exp ((t i : ℂ) * Complex.I) := by
    intro i
    have he0_ne : e0 i ≠ 0 := by
      intro h0
      have hz0 := hz_re_pos i
      rw [h0, div_zero, Complex.zero_re] at hz0
      exact lt_irrefl 0 hz0
    have hz_ne : z i ≠ 0 := by
      intro h0
      have hz0 := hz_re_pos i
      change 0 < (z i).re at hz0
      rw [h0, Complex.zero_re] at hz0
      exact lt_irrefl 0 hz0
    have he0_step : e0 (i + 1) = ω * e0 i := by
      dsimp [e0]
      rw [AddChar.map_add_eq_mul]
      ring
    have hω_ne : ω ≠ 0 := by
      rw [hω_exp]
      exact Complex.exp_ne_zero _
    have hfac : e (i + 1) / e i = ω * (z (i + 1) / z i) := by
      dsimp [z]
      rw [he0_step]
      field_simp [he_ne_zero i, he0_ne, hω_ne]
    have hz_norm_ne : (‖z i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
    have hnorm_div : (‖z (i + 1)‖ : ℂ) / (‖z i‖ : ℂ) = ((‖z (i + 1)‖ / ‖z i‖ : ℝ) : ℂ) := by
      simp
    have hexp_mul : Complex.exp ((2 * θ : ℝ) * Complex.I) *
        (Complex.exp ((α (i + 1) : ℂ) * Complex.I) / Complex.exp ((α i : ℂ) * Complex.I)) =
        Complex.exp ((t i : ℂ) * Complex.I) := by
      rw [← Complex.exp_sub, ← Complex.exp_add]
      congr 1
      dsimp [t]
      push_cast; ring
    calc e (i + 1) / e i
        = ω * (z (i + 1) / z i) := hfac
      _ = Complex.exp ((2 * θ : ℝ) * Complex.I) *
            (((‖z (i + 1)‖ : ℂ) * Complex.exp ((α (i + 1) : ℂ) * Complex.I)) /
              ((‖z i‖ : ℂ) * Complex.exp ((α i : ℂ) * Complex.I))) := by
            conv_lhs => rw [hz_eq (i + 1), hz_eq i, hω_exp]
      _ = ((‖z (i + 1)‖ : ℂ) / (‖z i‖ : ℂ)) *
            (Complex.exp ((2 * θ : ℝ) * Complex.I) *
              (Complex.exp ((α (i + 1) : ℂ) * Complex.I) / Complex.exp ((α i : ℂ) * Complex.I))) := by
            field_simp [hz_norm_ne, Complex.exp_ne_zero]
      _ = ((‖z (i + 1)‖ / ‖z i‖ : ℝ) : ℂ) * Complex.exp ((t i : ℂ) * Complex.I) := by
            rw [hnorm_div, hexp_mul]
  have ht_bounds : ∀ i : ZMod N, 0 < t i ∧ t i < Real.pi := by
    intro i
    have hlt1 : -Real.pi < t i := by
      have h1 := (hα_range (i + 1)).1
      have h2 := (hα_range i).2
      dsimp [t]
      linarith
    have hlt2 : t i < 2 * Real.pi := by
      have h1 := (hα_range (i + 1)).2
      have h2 := (hα_range i).1
      dsimp [t]
      linarith
    have hsin_t : 0 < Real.sin (t i) := by
      have him_pos : 0 < (e (i + 1) / e i).im := by
        have hmul : (star (e i) * e (i + 1)).im = ‖e i‖ ^ 2 * (e (i + 1) / e i).im := by
          have hs : star (e i) * e (i + 1) = ((‖e i‖ ^ 2 : ℝ) : ℂ) * (e (i + 1) / e i) := by
            calc star (e i) * e (i + 1) = (star (e i) * e i) * (e (i + 1) / e i) := by
                  field_simp [he_ne_zero i]
              _ = ((‖e i‖ ^ 2 : ℝ) : ℂ) * (e (i + 1) / e i) := by rw [star_mul_self_eq]
          rw [hs, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        have hst := hturn_step_pos i
        rw [hmul] at hst
        exact pos_of_mul_pos_right hst (sq_nonneg _)
      rw [he_ratio i, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him_pos
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero] at him_pos
      have hzn : 0 ≤ ‖z (i + 1)‖ / ‖z i‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
      exact pos_of_mul_pos_right him_pos hzn
    exact pos_lt_pi_of_sin_pos hlt1 hlt2 hsin_t
  have ht_sum : ∑ i : ZMod N, t i = 2 * Real.pi := by
    have htele : ∑ i : ZMod N, (α (i + 1) - α i) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hs : ∑ i : ZMod N, α (i + 1) = ∑ i : ZMod N, α i :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) (fun i => α (i + 1)) α (fun _ => rfl)
      linarith
    calc ∑ i : ZMod N, t i = (∑ _i : ZMod N, 2 * θ) + ∑ i : ZMod N, (α (i + 1) - α i) := by
          dsimp [t]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (N : ℝ) * (2 * θ) + 0 := by
          rw [htele, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = 2 * Real.pi := by rw [add_zero]; dsimp [θ]; field_simp [hN_pos.ne']
  intro i j hij1 hij2
  let φ : ℕ → ℝ := fun s => ∑ u ∈ Finset.range s, t (i + (u : ZMod N))
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_succ : ∀ s : ℕ, φ (s + 1) = φ s + t (i + (s : ZMod N)) := fun s =>
    Finset.sum_range_succ _ s
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun s => ?_
    rw [hφ_succ]
    linarith [(ht_bounds (i + (s : ZMod N))).1]
  have hφ_N : φ N = 2 * Real.pi := by
    dsimp [φ]
    have heq_bij : (∑ u ∈ Finset.range N, t (i + (u : ZMod N))) = ∑ b : ZMod N, t b := by
      refine Finset.sum_bij (fun u (_ : u ∈ Finset.range N) => i + (u : ZMod N))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          rw [Finset.mem_range] at ha hb
          have hsub : (a : ZMod N) = (b : ZMod N) := add_left_cancel hab
          have ha' : ((a : ZMod N).val) = a := ZMod.val_natCast_of_lt ha
          have hb' : ((b : ZMod N).val) = b := ZMod.val_natCast_of_lt hb
          rw [← ha', ← hb', hsub])
        (fun b _ => by
          refine ⟨(b - i).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
          rw [ZMod.natCast_zmod_val]; ring)
        (fun _ _ => rfl)
    rw [heq_bij, ht_sum]
  have he_dir : ∀ s : ℕ, e (i + (s : ZMod N)) / e i =
      ((‖e (i + (s : ZMod N))‖ / ‖e i‖ : ℝ) : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I) := by
    intro s
    induction s with
    | zero =>
      have hei_norm : ‖e i‖ ≠ 0 := norm_ne_zero_iff.mpr (he_ne_zero i)
      simp [φ, div_self (he_ne_zero i), div_self hei_norm]
    | succ s ih =>
      have heq : e (i + ((s + 1 : ℕ) : ZMod N)) / e i =
          (e (i + (s : ZMod N) + 1) / e (i + (s : ZMod N))) * (e (i + (s : ZMod N)) / e i) := by
        have hcast : i + ((s + 1 : ℕ) : ZMod N) = i + (s : ZMod N) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [he_ne_zero i, he_ne_zero (i + (s : ZMod N))]
      rw [heq, ih, he_ratio (i + (s : ZMod N))]
      have hmul_exp : Complex.exp ((t (i + (s : ZMod N)) : ℂ) * Complex.I) *
          Complex.exp ((φ s : ℂ) * Complex.I) = Complex.exp ((φ (s + 1) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, hφ_succ]
        congr 1; push_cast; ring
      have hnorm_mul : (‖z (i + (s : ZMod N) + 1)‖ / ‖z (i + (s : ZMod N))‖) *
          (‖e (i + (s : ZMod N))‖ / ‖e i‖) =
          ‖e (i + ((s + 1 : ℕ) : ZMod N))‖ / ‖e i‖ := by
        have h1 : ‖e (i + (s : ZMod N) + 1) / e (i + (s : ZMod N))‖ =
            ‖z (i + (s : ZMod N) + 1)‖ / ‖z (i + (s : ZMod N))‖ := by
          rw [he_ratio (i + (s : ZMod N)), norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (div_nonneg (norm_nonneg _) (norm_nonneg _)), Complex.norm_exp_ofReal_mul_I, mul_one]
        have h2 : ‖e (i + (s : ZMod N) + 1) / e (i + (s : ZMod N))‖ =
            ‖e (i + (s : ZMod N) + 1)‖ / ‖e (i + (s : ZMod N))‖ := norm_div _ _
        rw [← h1, h2]
        have hcast : i + ((s + 1 : ℕ) : ZMod N) = i + (s : ZMod N) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [norm_ne_zero_iff.mpr (he_ne_zero (i + (s : ZMod N))),
          norm_ne_zero_iff.mpr (he_ne_zero i)]
      calc (((‖z (i + (s : ZMod N) + 1)‖ / ‖z (i + (s : ZMod N))‖ : ℝ) : ℂ) *
              Complex.exp ((t (i + (s : ZMod N)) : ℂ) * Complex.I)) *
            (((‖e (i + (s : ZMod N))‖ / ‖e i‖ : ℝ) : ℂ) * Complex.exp ((φ s : ℂ) * Complex.I))
          = ((((‖z (i + (s : ZMod N) + 1)‖ / ‖z (i + (s : ZMod N))‖) *
              (‖e (i + (s : ZMod N))‖ / ‖e i‖) : ℝ) : ℂ)) *
              (Complex.exp ((t (i + (s : ZMod N)) : ℂ) * Complex.I) *
                Complex.exp ((φ s : ℂ) * Complex.I)) := by
            push_cast; ring
        _ = ((‖e (i + ((s + 1 : ℕ) : ZMod N))‖ / ‖e i‖ : ℝ) : ℂ) *
              Complex.exp ((φ (s + 1) : ℂ) * Complex.I) := by
            rw [hnorm_mul, hmul_exp]
  have he_dir_im : ∀ s : ℕ, (e (i + (s : ZMod N)) / e i).im =
      (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s) := by
    intro s
    rw [he_dir s, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
  have hsum_all_zero : ∑ s ∈ Finset.range N, (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s) = 0 := by
    have htele_c : ∑ s ∈ Finset.range N, e (i + (s : ZMod N)) = 0 := by
      have hterm : ∀ s : ℕ, e (i + (s : ZMod N)) =
          x (i + ((s + 1 : ℕ) : ZMod N)) - x (i + (s : ZMod N)) := by
        intro s
        dsimp [e]
        have hcast : i + (s : ZMod N) + 1 = i + ((s + 1 : ℕ) : ZMod N) := by push_cast; ring
        rw [hcast]
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun s => x (i + (s : ZMod N))) N]
      simp
    have hdiv_zero : (∑ s ∈ Finset.range N, e (i + (s : ZMod N)) / e i).im = 0 := by
      rw [← Finset.sum_div, htele_c, zero_div, Complex.zero_im]
    rw [Complex.im_sum] at hdiv_zero
    simpa [he_dir_im] using hdiv_zero
  let m : ℕ := (j - i).val
  have hm_lt : m < N := ZMod.val_lt (j - i)
  have hm_ne0 : m ≠ 0 := by
    intro h0
    apply hij1
    have hsub : j - i = 0 := by
      rw [← ZMod.natCast_zmod_val (j - i)]
      change (m : ZMod N) = 0
      rw [h0, Nat.cast_zero]
    linear_combination hsub
  have hm_ne1 : m ≠ 1 := by
    intro h1
    apply hij2
    have hm_cast : (m : ZMod N) = j - i := ZMod.natCast_zmod_val (j - i)
    rw [h1, Nat.cast_one] at hm_cast
    linear_combination -hm_cast
  have hm_ge2 : 2 ≤ m := by omega
  have hxj_sum : x j - x i = ∑ s ∈ Finset.range m, e (i + (s : ZMod N)) := by
    have hterm : ∀ s : ℕ, e (i + (s : ZMod N)) =
        x (i + ((s + 1 : ℕ) : ZMod N)) - x (i + (s : ZMod N)) := by
      intro s
      dsimp [e]
      have hcast : i + (s : ZMod N) + 1 = i + ((s + 1 : ℕ) : ZMod N) := by push_cast; ring
      rw [hcast]
    simp_rw [hterm, Finset.sum_range_sub (fun s => x (i + (s : ZMod N))) m]
    have hm_cast : (m : ZMod N) = j - i := ZMod.natCast_zmod_val (j - i)
    have hij_eq : i + (j - i) = j := by ring
    simp [hm_cast, hij_eq]
  have hstar_eq : (star (e i) * (x j - x i)).im =
      ‖e i‖ ^ 2 * ∑ s ∈ Finset.range m, (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s) := by
    have hdiv : star (e i) * (x j - x i) = ((‖e i‖ ^ 2 : ℝ) : ℂ) * ((x j - x i) / e i) := by
      calc star (e i) * (x j - x i) = (star (e i) * e i) * ((x j - x i) / e i) := by
            field_simp [he_ne_zero i]
        _ = ((‖e i‖ ^ 2 : ℝ) : ℂ) * ((x j - x i) / e i) := by rw [star_mul_self_eq]
    rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hxj_sum, Finset.sum_div, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => he_dir_im s
  have hsum_pos : 0 < ∑ s ∈ Finset.range m, (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s) := by
    by_cases hφm : φ (m - 1) ≤ Real.pi
    · have hnonneg : ∀ s ∈ Finset.range m,
          0 ≤ (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s) := by
        intro s hs
        rw [Finset.mem_range] at hs
        have hle : φ s ≤ φ (m - 1) := hφ_mono.monotone (by omega)
        have hge0 : 0 ≤ φ s := hφ_zero ▸ hφ_mono.monotone (Nat.zero_le s)
        exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.sin_nonneg_of_nonneg_of_le_pi hge0 (hle.trans hφm))
      have h1_mem : 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have h1_pos : 0 < (‖e (i + (1 : ZMod N))‖ / ‖e i‖) * Real.sin (φ 1) := by
        have hφ1 : φ 1 = t i := by simp [φ]
        have ht1 := ht_bounds i
        have hsin1 : 0 < Real.sin (φ 1) := by
          rw [hφ1]
          exact Real.sin_pos_of_pos_of_lt_pi ht1.1 ht1.2
        have hratio_pos : 0 < ‖e (i + (1 : ZMod N))‖ / ‖e i‖ :=
          div_pos (norm_pos_iff.mpr (he_ne_zero _)) (norm_pos_iff.mpr (he_ne_zero i))
        exact mul_pos hratio_pos hsin1
      exact Finset.sum_pos' hnonneg ⟨1, h1_mem, by simpa using h1_pos⟩
    · have hpi_lt : Real.pi < φ (m - 1) := not_le.mp hφm
      have hsplit_N : ∑ s ∈ Finset.range N, (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s) =
          (∑ s ∈ Finset.range m, (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s)) +
          ∑ s ∈ Finset.Ico m N, (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s) := by
        have hIco : Finset.Ico 0 m = Finset.range m := by ext; simp
        have hIcoN : Finset.Ico 0 N = Finset.range N := by ext; simp
        rw [← hIcoN, ← hIco, Finset.sum_Ico_consecutive _ (Nat.zero_le m) hm_lt.le]
      have htail_neg : ∀ s ∈ Finset.Ico m N,
          (‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s) < 0 := by
        intro s hs
        rw [Finset.mem_Ico] at hs
        have hlo : Real.pi < φ s := hpi_lt.trans (hφ_mono (by omega))
        have hhi : φ s < 2 * Real.pi := hφ_N ▸ hφ_mono hs.2
        have hsin_neg : Real.sin (φ s) < 0 := by
          have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < φ s - Real.pi)
            (by linarith : φ s - Real.pi < Real.pi)
          rw [Real.sin_sub_pi] at h
          linarith
        have hratio_pos : 0 < ‖e (i + (s : ZMod N))‖ / ‖e i‖ :=
          div_pos (norm_pos_iff.mpr (he_ne_zero _)) (norm_pos_iff.mpr (he_ne_zero i))
        exact mul_neg_of_pos_of_neg hratio_pos hsin_neg
      have hne_Ico : (Finset.Ico m N).Nonempty := ⟨m, Finset.mem_Ico.mpr ⟨le_refl m, hm_lt⟩⟩
      have hpos : 0 < ∑ s ∈ Finset.Ico m N, -((‖e (i + (s : ZMod N))‖ / ‖e i‖) * Real.sin (φ s)) :=
        Finset.sum_pos (fun s hs => neg_pos.mpr (htail_neg s hs)) hne_Ico
      rw [Finset.sum_neg_distrib] at hpos
      linarith
  rw [hstar_eq]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (he_ne_zero i))) hsum_pos

private lemma dominatedModes_imp_simpleConvex {N : ℕ} [NeZero N] (hN : 3 ≤ N) (x : ZMod N → ℂ)
    (hdom : dominatedModes (ZMod.dft x)) : simpleConvex x := by
  have hturns := dominatedModes_turns_pos hN x hdom
  have hpts : ∀ i j : ZMod N, 0 ≤ (star (x (i + 1) - x i) * (x j - x i)).im := by
    intro i j
    by_cases hij1 : j = i
    · subst hij1; simp
    · by_cases hij2 : j = i + 1
      · subst hij2
        exact (star_mul_self_im _).ge
      · exact (hturns i j hij1 hij2).le
  have hsupp : supportsHull (· + 1) x :=
    (supportsHull_iff_points (· + 1) x).mpr ⟨1, Or.inl rfl, fun i j => by simpa using hpts i j⟩
  have hedge : ∀ i : ZMod N, x (i + 1) - x i ≠ 0 := by
    intro i h0
    have hij_ex : ∃ j : ZMod N, j ≠ i ∧ j ≠ i + 1 := by
      refine ⟨i + (2 : ZMod N), ?_, ?_⟩
      · intro heq
        have h20 : (2 : ZMod N) = 0 := by linear_combination heq
        exact two_ne_zero_zmod hN h20
      · intro heq
        have h21 : (2 : ZMod N) = (1 : ZMod N) := add_left_cancel heq
        exact one_ne_zero_zmod hN (by linear_combination h21)
    obtain ⟨j, hj1, hj2⟩ := hij_ex
    have hp := hturns i j hj1 hj2
    simp [h0] at hp
  have him_r : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).im = r * w.im := by
    intro r w
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hsimple : simpleWalk (· + 1) x := by
    intro ⟨i, t, ht⟩ ⟨j, s, hs⟩ hep
    by_cases hij : i = j
    · subst hij
      dsimp [edgePoint] at hep
      have hmul : (t : ℂ) * (x (i + 1) - x i) = (s : ℂ) * (x (i + 1) - x i) := by
        linear_combination hep
      have hts : t = s := Complex.ofReal_injective (mul_right_cancel₀ (hedge i) hmul)
      subst hts
      rfl
    · exfalso
      dsimp [edgePoint] at hep
      by_cases hij1 : j = i + 1
      · subst hij1
        have hmul : star (x (i + 1) - x i) * ((t : ℂ) * (x (i + 1) - x i)) =
            star (x (i + 1) - x i) *
              ((x (i + 1) - x i) + (s : ℂ) * (x (i + 1 + 1) - x (i + 1))) := by
          congr 1; linear_combination hep
        have him := congrArg Complex.im hmul
        have him_lhs : (star (x (i + 1) - x i) * ((t : ℂ) * (x (i + 1) - x i))).im = 0 := by
          rw [mul_left_comm, him_r, star_mul_self_im, mul_zero]
        have him_rhs : (star (x (i + 1) - x i) *
            ((x (i + 1) - x i) + (s : ℂ) * (x (i + 1 + 1) - x (i + 1)))).im =
            s * (star (x (i + 1) - x i) * (x (i + 1 + 1) - x i)).im := by
          have hc : (star (x (i + 1) - x i) * (x (i + 1) - x i)).im = 0 := star_mul_self_im _
          have hsub : x (i + 1 + 1) - x (i + 1) = (x (i + 1 + 1) - x i) - (x (i + 1) - x i) := by
            ring
          rw [mul_add, Complex.add_im, hc, zero_add, mul_left_comm, him_r, hsub, mul_sub,
            Complex.sub_im, hc, sub_zero]
        rw [him_lhs, him_rhs] at him
        have hne_turn : (star (x (i + 1) - x i) * (x (i + 1 + 1) - x i)).im ≠ 0 := by
          have h2ne0 : i + 1 + 1 ≠ i := by
            intro h
            have h20 : (2 : ZMod N) = 0 := by linear_combination h
            exact two_ne_zero_zmod hN h20
          have h2ne1 : i + 1 + 1 ≠ i + 1 := by
            intro h
            have h10 : (1 : ZMod N) = 0 := by linear_combination h
            exact one_ne_zero_zmod hN h10
          exact (hturns i (i + 1 + 1) h2ne0 h2ne1).ne'
        have hs0 : s = 0 := (mul_eq_zero.mp him.symm).resolve_right hne_turn
        rw [hs0, Complex.ofReal_zero, zero_mul, add_zero] at hep
        have hmul1 : (t : ℂ) * (x (i + 1) - x i) = 1 * (x (i + 1) - x i) := by
          linear_combination hep
        have ht1 : t = 1 := Complex.ofReal_injective (mul_right_cancel₀ (hedge i) hmul1)
        linarith [ht.2]
      · by_cases hij2 : j + 1 = i
        · have hmul : star (x (j + 1) - x j) * ((s : ℂ) * (x (j + 1) - x j)) =
              star (x (j + 1) - x j) *
                ((x i - x j) + (t : ℂ) * (x (i + 1) - x i)) := by
            congr 1; linear_combination -hep
          have him := congrArg Complex.im hmul
          have him_lhs : (star (x (j + 1) - x j) * ((s : ℂ) * (x (j + 1) - x j))).im = 0 := by
            rw [mul_left_comm, him_r, star_mul_self_im, mul_zero]
          have him_rhs : (star (x (j + 1) - x j) *
              ((x i - x j) + (t : ℂ) * (x (i + 1) - x i))).im =
              t * (star (x (j + 1) - x j) * (x (i + 1) - x j)).im := by
            have hc : (star (x (j + 1) - x j) * (x (j + 1) - x j)).im = 0 := star_mul_self_im _
            have hxi : x i - x j = x (j + 1) - x j := by rw [hij2]
            have hsub : x (i + 1) - x i = (x (i + 1) - x j) - (x (j + 1) - x j) := by
              rw [hij2]; ring
            rw [mul_add, Complex.add_im, hxi, hc, zero_add, mul_left_comm, him_r, hsub, mul_sub,
              Complex.sub_im, hc, sub_zero]
          rw [him_lhs, him_rhs] at him
          have hne_turn : (star (x (j + 1) - x j) * (x (i + 1) - x j)).im ≠ 0 := by
            have h1ne0 : i + 1 ≠ j := by
              intro h
              exact two_ne_zero_zmod hN (by linear_combination (by rw [← hij2] : j + 1 = i) + h)
            have h1ne1 : i + 1 ≠ j + 1 := by
              intro h
              rw [hij2] at h
              have h10 : (1 : ZMod N) = 0 := by linear_combination h
              exact one_ne_zero_zmod hN h10
            exact (hturns j (i + 1) h1ne0 h1ne1).ne'
          have ht0 : t = 0 := (mul_eq_zero.mp him.symm).resolve_right hne_turn
          rw [ht0, Complex.ofReal_zero, zero_mul, add_zero] at hep
          have hmul1 : (s : ℂ) * (x (j + 1) - x j) = 1 * (x (j + 1) - x j) := by
            rw [← hij2] at hep; linear_combination -hep
          have hs1 : s = 1 := Complex.ofReal_injective (mul_right_cancel₀ (hedge j) hmul1)
          linarith [hs.2]
        · have hmul : star (x (i + 1) - x i) * ((t : ℂ) * (x (i + 1) - x i)) =
              star (x (i + 1) - x i) *
                ((1 - s : ℝ) • (x j - x i) + (s : ℂ) * (x (j + 1) - x i)) := by
            congr 1
            rw [Complex.real_smul]
            push_cast
            linear_combination hep
          have him := congrArg Complex.im hmul
          have him_lhs : (star (x (i + 1) - x i) * ((t : ℂ) * (x (i + 1) - x i))).im = 0 := by
            rw [mul_left_comm, him_r, star_mul_self_im, mul_zero]
          have him_rhs : (star (x (i + 1) - x i) *
              ((1 - s : ℝ) • (x j - x i) + (s : ℂ) * (x (j + 1) - x i))).im =
              (1 - s) * (star (x (i + 1) - x i) * (x j - x i)).im +
              s * (star (x (i + 1) - x i) * (x (j + 1) - x i)).im := by
            rw [Complex.real_smul, mul_add, Complex.add_im,
              mul_left_comm (star (x (i + 1) - x i)) (↑(1 - s)),
              mul_left_comm (star (x (i + 1) - x i)) (↑s), him_r, him_r]
          rw [him_lhs, him_rhs] at him
          have hp1 : 0 < (star (x (i + 1) - x i) * (x j - x i)).im :=
            hturns i j (Ne.symm hij) hij1
          have hp2 : 0 < (star (x (i + 1) - x i) * (x (j + 1) - x i)).im :=
            hturns i (j + 1) hij2 (fun h => hij (add_right_cancel h).symm)
          have h1s : 0 < 1 - s := by linarith [hs.2]
          have hcomb : 0 < (1 - s) * (star (x (i + 1) - x i) * (x j - x i)).im +
              s * (star (x (i + 1) - x i) * (x (j + 1) - x i)).im := by
            have ha := mul_pos h1s hp1
            have hb := mul_nonneg hs.1 hp2.le
            linarith
          linarith
  exact ⟨hsimple, hsupp⟩

end OMA.P_mo_233946

/-- Proof of `OMA.S_mo_233946.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_233946.main := by
  intro n hn hn3 x
  refine ⟨OMA.P_mo_233946.simpleWalk_iff_gramSimple x,
    OMA.P_mo_233946.supportsHull_iff_gramSupport x,
    OMA.P_mo_233946.supportsHull_iff_psdSupport x, ?_,
    OMA.P_mo_233946.dominatedModes_imp_simpleConvex hn3 x⟩
  exact and_congr (OMA.P_mo_233946.simpleWalk_iff_gramSimple x)
    (OMA.P_mo_233946.supportsHull_iff_gramSupport x)
