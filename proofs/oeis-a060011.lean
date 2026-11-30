import OMAStatements.S_oeis_a060011
import Mathlib

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma digitalRoot_eq_of_mod_nine {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hmod : a % 9 = b % 9) :
    OMA.S_oeis_a060011.digitalRoot a = OMA.S_oeis_a060011.digitalRoot b := by
  rw [OMA.S_oeis_a060011.digitalRoot, OMA.S_oeis_a060011.digitalRoot,
    if_neg (by omega), if_neg (by omega)]
  omega

private lemma catalan_pos_all (n : ℕ) : 0 < catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  nlinarith

private def coprimeProd : ℕ → ℕ
  | 0 => 1
  | m + 1 => coprimeProd m * ((3 * m + 1) * (3 * m + 2))

private lemma factorial_three_mul (m : ℕ) :
    (3 * m).factorial = 3 ^ m * m.factorial * coprimeProd m := by
  induction m with
  | zero => simp [coprimeProd]
  | succ m ih =>
    have hstep : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      ih, pow_succ, Nat.factorial_succ, coprimeProd]
    ring

private lemma coprimeProd_zmod9 (m : ℕ) :
    (coprimeProd m : ZMod 9) = (2 : ZMod 9) ^ m := by
  induction m with
  | zero => simp [coprimeProd]
  | succ m ih =>
    rw [coprimeProd, Nat.cast_mul, ih, pow_succ]
    congr 1
    have hpair : (3 * m + 1) * (3 * m + 2) = 9 * (m * m + m) + 2 := by ring
    rw [hpair]
    push_cast
    have h9 : (9 : ZMod 9) = 0 := by decide
    rw [h9, zero_mul, zero_add]

private lemma catalan_trisect_prod_eq (k : ℕ) :
    (3 * k + 1) * catalan (3 * k) * coprimeProd k ^ 2 =
      (2 * k).choose k * coprimeProd (2 * k) := by
  have hcat := succ_mul_catalan_eq_centralBinom (3 * k)
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (3 * k) = 6 * k by omega] at hcat
  have hch6 := Nat.choose_mul_factorial_mul_factorial (show 3 * k ≤ 6 * k by omega)
  rw [show 6 * k - 3 * k = 3 * k by omega] at hch6
  have hch2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at hch2
  have hf6 : (6 * k).factorial = 3 ^ (2 * k) * (2 * k).factorial * coprimeProd (2 * k) := by
    rw [show 6 * k = 3 * (2 * k) by omega, factorial_three_mul]
  have hf3 : (3 * k).factorial = 3 ^ k * k.factorial * coprimeProd k := factorial_three_mul k
  have hpos : 0 < 3 ^ (2 * k) * (k.factorial * k.factorial) := by
    have hk : 0 < k.factorial := Nat.factorial_pos k
    positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc 3 ^ (2 * k) * (k.factorial * k.factorial) *
        ((3 * k + 1) * catalan (3 * k) * coprimeProd k ^ 2)
      = (6 * k).choose (3 * k) * (3 ^ k * k.factorial * coprimeProd k) *
          (3 ^ k * k.factorial * coprimeProd k) := by
          rw [hcat]
          ring
    _ = (6 * k).factorial := by rw [← hf3, hch6]
    _ = 3 ^ (2 * k) * ((2 * k).choose k * k.factorial * k.factorial) * coprimeProd (2 * k) := by
          rw [hf6, ← hch2]
    _ = 3 ^ (2 * k) * (k.factorial * k.factorial) *
          ((2 * k).choose k * coprimeProd (2 * k)) := by ring

private lemma pow7_three_zmod9 (q : ℕ) : ((7 : ZMod 9) ^ (3 * q)) = 1 := by
  rw [pow_mul]
  have h73 : (7 : ZMod 9) ^ 3 = 1 := by decide
  rw [h73, one_pow]

private lemma three_mul_succ_mul_pow7_zmod9 (k : ℕ) :
    ((3 * k + 1 : ℕ) : ZMod 9) * (7 : ZMod 9) ^ k = 1 := by
  have hk_div : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  set q := k / 3
  set rem := k % 3
  have hrem : rem < 3 := Nat.mod_lt k (by omega)
  rw [hk_div, pow_add, pow7_three_zmod9 q, one_mul]
  have hcast : ((3 * (3 * q + rem) + 1 : ℕ) : ZMod 9) = ((3 * rem + 1 : ℕ) : ZMod 9) := by
    have hlin : 3 * (3 * q + rem) + 1 = 9 * q + (3 * rem + 1) := by ring
    rw [hlin]
    push_cast
    have h9 : (9 : ZMod 9) = 0 := by decide
    rw [h9, zero_mul, zero_add]
  rw [hcast]
  interval_cases rem <;> decide

private lemma blockDigit_eq_catalan_trisect (k : ℕ) :
    OMA.S_oeis_a060011.blockDigit k = OMA.S_oeis_a060011.digitalRoot (catalan (3 * k)) := by
  rw [OMA.S_oeis_a060011.blockDigit]
  apply digitalRoot_eq_of_mod_nine
  · have hch : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
    positivity
  · exact catalan_pos_all (3 * k)
  · rw [← ZMod.natCast_eq_natCast_iff']
    have hid := congr_arg (fun m : ℕ => (m : ZMod 9)) (catalan_trisect_prod_eq k)
    push_cast at hid
    rw [coprimeProd_zmod9 k, coprimeProd_zmod9 (2 * k)] at hid
    have hmul := congr_arg (fun z : ZMod 9 => z * (7 : ZMod 9) ^ (2 * k)) hid
    have hpow28 : (2 : ZMod 9) ^ (2 * k) * (7 : ZMod 9) ^ k = 1 := by
      rw [pow_mul, ← mul_pow]
      have h28 : ((2 : ZMod 9) ^ 2 * 7) = 1 := by decide
      rw [h28, one_pow]
    have h2sq : ((2 : ZMod 9) ^ k) ^ 2 = (2 : ZMod 9) ^ (2 * k) := by
      rw [← pow_mul, mul_comm]
    have h7sq : (7 : ZMod 9) ^ (2 * k) = (7 : ZMod 9) ^ k * (7 : ZMod 9) ^ k := by
      rw [← pow_add, two_mul]
    have h1 := three_mul_succ_mul_pow7_zmod9 k
    push_cast at h1
    have hlhs : ((3 * (k : ZMod 9) + 1) * (catalan (3 * k) : ZMod 9) * ((2 : ZMod 9) ^ k) ^ 2) *
        (7 : ZMod 9) ^ (2 * k) = (catalan (3 * k) : ZMod 9) := by
      rw [h2sq, h7sq]
      calc ((3 * (k : ZMod 9) + 1) * (catalan (3 * k) : ZMod 9) * (2 : ZMod 9) ^ (2 * k)) *
            ((7 : ZMod 9) ^ k * (7 : ZMod 9) ^ k)
          = ((3 * (k : ZMod 9) + 1) * (7 : ZMod 9) ^ k) * (catalan (3 * k) : ZMod 9) *
              ((2 : ZMod 9) ^ (2 * k) * (7 : ZMod 9) ^ k) := by ring
        _ = 1 * (catalan (3 * k) : ZMod 9) * 1 := by rw [h1, hpow28]
        _ = (catalan (3 * k) : ZMod 9) := by ring
    have hrhs : (((2 * k).choose k : ZMod 9) * (2 : ZMod 9) ^ (2 * k)) *
        (7 : ZMod 9) ^ (2 * k) = (((2 * k).choose k * 7 ^ k : ℕ) : ZMod 9) := by
      push_cast
      rw [h7sq]
      calc (((2 * k).choose k : ZMod 9) * (2 : ZMod 9) ^ (2 * k)) *
            ((7 : ZMod 9) ^ k * (7 : ZMod 9) ^ k)
          = ((2 * k).choose k : ZMod 9) * (7 : ZMod 9) ^ k *
              ((2 : ZMod 9) ^ (2 * k) * (7 : ZMod 9) ^ k) := by ring
        _ = ((2 * k).choose k : ZMod 9) * (7 : ZMod 9) ^ k * 1 := by rw [hpow28]
        _ = ((2 * k).choose k : ZMod 9) * (7 : ZMod 9) ^ k := by ring
    rw [hlhs, hrhs] at hmul
    exact hmul.symm

private noncomputable def approxPoly (k : ℕ) (w : ℝ) : ℝ :=
  1 - 2 * ∑ i ∈ Finset.range k, (catalan i : ℝ) * w ^ (i + 1)

private lemma choose_two_mul_step (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) + 2 * catalan k = 4 * (2 * k).choose k := by
  have h1 := Nat.succ_mul_centralBinom_succ k
  have h2 := succ_mul_catalan_eq_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h1
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  nlinarith

private def scaledNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => 4 * 10 ^ n * scaledNum k n - 2 * catalan k

private lemma scaledNum_ge_choose (k n : ℕ) :
    (2 * k).choose k ≤ scaledNum k n := by
  induction k with
  | zero => simp [scaledNum]
  | succ k ih =>
    rw [scaledNum]
    have hstep := choose_two_mul_step k
    have hpow : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
    have hmul : 4 * (2 * k).choose k ≤ 4 * 10 ^ n * scaledNum k n := by nlinarith
    omega

private lemma scaledNum_zmod9 (k n : ℕ) :
    (scaledNum k n : ZMod 9) = ((2 * k).choose k : ZMod 9) := by
  induction k with
  | zero => simp [scaledNum]
  | succ k ih =>
    have hge : 2 * catalan k ≤ 4 * 10 ^ n * scaledNum k n := by
      have hstep := choose_two_mul_step k
      have h1 := scaledNum_ge_choose k n
      have hpow : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
      nlinarith
    have hcast : ((scaledNum (k + 1) n : ℕ) : ZMod 9) =
        4 * (10 : ZMod 9) ^ n * (scaledNum k n : ZMod 9) - 2 * (catalan k : ZMod 9) := by
      rw [scaledNum, Nat.cast_sub hge]
      push_cast
      rfl
    have h10 : (10 : ZMod 9) = 1 := by decide
    rw [hcast, h10, one_pow, mul_one, ih]
    have hstep := congr_arg (fun m : ℕ => (m : ZMod 9)) (choose_two_mul_step k)
    push_cast at hstep
    linear_combination -hstep

private lemma approxPoly_succ (k : ℕ) (w : ℝ) :
    approxPoly (k + 1) w = approxPoly k w - 2 * (catalan k : ℝ) * w ^ (k + 1) := by
  rw [approxPoly, approxPoly, Finset.sum_range_succ]
  ring

private lemma scaledNum_cast_eq_approxPoly (k n : ℕ) :
    (scaledNum k n : ℝ) =
      (4 : ℝ) ^ k * (10 : ℝ) ^ (k * n) * approxPoly k (1 / (4 * (10 : ℝ) ^ n)) := by
  induction k with
  | zero => simp [scaledNum, approxPoly]
  | succ k ih =>
    have hge : 2 * catalan k ≤ 4 * 10 ^ n * scaledNum k n := by
      have hstep := choose_two_mul_step k
      have h1 := scaledNum_ge_choose k n
      have hpow : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
      nlinarith
    rw [scaledNum, Nat.cast_sub hge]
    push_cast
    rw [ih, approxPoly_succ]
    set p10 : ℝ := (10 : ℝ) ^ n
    have hp10_ne : p10 ≠ 0 := by positivity
    have hkn : (10 : ℝ) ^ ((k + 1) * n) = (10 : ℝ) ^ (k * n) * p10 := by
      rw [show (k + 1) * n = k * n + n by ring, pow_add]
    have hw_pow : (1 / (4 * p10)) ^ (k + 1) = 1 / ((4 : ℝ) ^ (k + 1) * ((10 : ℝ) ^ (k * n) * p10)) := by
      rw [← hkn, show (10 : ℝ) ^ ((k + 1) * n) = p10 ^ (k + 1) by
        dsimp only [p10]; rw [← pow_mul, mul_comm]]
      rw [one_div_pow, mul_pow]
    rw [hkn, hw_pow]
    field_simp
    ring

private noncomputable def errBoundConst (k : ℕ) : ℝ :=
  4 + 4 * ∑ p ∈ Finset.range k ×ˢ Finset.range k, (catalan p.1 * catalan p.2 : ℝ)

private lemma approxPoly_sq_bounds (k : ℕ) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) :
    0 < approxPoly k w ^ 2 - (1 - 4 * w) ∧
      approxPoly k w ^ 2 - (1 - 4 * w) ≤ errBoundConst k * w ^ (k + 1) := by
  cases k with
  | zero =>
    dsimp only [approxPoly, errBoundConst]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, one_pow,
      Finset.product_empty, add_zero, zero_add, pow_one]
    constructor <;> linarith
  | succ m =>
    set S : ℝ := ∑ i ∈ Finset.range (m + 1), (catalan i : ℝ) * w ^ (i + 1)
    have hexpand : approxPoly (m + 1) w ^ 2 - (1 - 4 * w) = 4 * w - 4 * S + 4 * S ^ 2 := by
      dsimp only [approxPoly]
      ring
    have hS2 : S ^ 2 = ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
        (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2) := by
      dsimp only [S]
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      have hexp : p.1 + 1 + (p.2 + 1) = p.1 + p.2 + 2 := by omega
      rw [← hexp, pow_add]
      ring
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1))
      (fun p : ℕ × ℕ => p.1 + p.2 < m)
      (fun p => (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2))).symm
    have hlow_eq :
        ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 < m),
          (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2) = S - w := by
      set slice : ℕ → Finset (ℕ × ℕ) := fun t => (Finset.range (t + 1)).image (fun a => (a, t - a))
      have hset : (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 < m) =
          (Finset.range m).biUnion slice := by
        ext ⟨a, b⟩
        simp only [slice, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hlt⟩
          exact ⟨a + b, hlt, a, by omega, rfl, by omega⟩
        · rintro ⟨t, ht, i, hi, rfl, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) slice := by
        intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [slice, Finset.mem_image, Finset.mem_range] at hp1 hp2
        obtain ⟨a₁, ha₁, rfl⟩ := hp1
        obtain ⟨a₂, ha₂, heq⟩ := hp2
        rw [Prod.mk.injEq] at heq
        omega
      rw [hset, Finset.sum_biUnion hdisj]
      have hinner : ∀ t ∈ Finset.range m,
          (∑ p ∈ slice t,
            (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2)) =
          (catalan (t + 1) : ℝ) * w ^ (t + 2) := by
        intro t _
        have hinj : ∀ a₁ ∈ Finset.range (t + 1), ∀ a₂ ∈ Finset.range (t + 1),
            (a₁, t - a₁) = (a₂, t - a₂) → a₁ = a₂ := by
          intro a₁ _ a₂ _ heq
          exact (Prod.mk.injEq _ _ _ _).mp heq |>.1
        dsimp only [slice]
        rw [Finset.sum_image hinj]
        have hcongr : ∑ a ∈ Finset.range (t + 1),
            (catalan a * catalan (t - a) : ℝ) * w ^ (a + (t - a) + 2) =
            (∑ a ∈ Finset.range (t + 1), (catalan a * catalan (t - a) : ℝ)) * w ^ (t + 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hle : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [show a + (t - a) + 2 = t + 2 by omega]
        rw [hcongr]
        congr 1
        have hc : catalan (t + 1) = ∑ a ∈ Finset.range (t + 1), catalan a * catalan (t - a) := by
          rw [catalan_succ t, ← Finset.sum_range (fun i => catalan i * catalan (t - i))]
        have hcr := congr_arg (fun z : ℕ => (z : ℝ)) hc
        push_cast at hcr
        exact hcr.symm
      rw [Finset.sum_congr rfl hinner]
      dsimp only [S]
      rw [Finset.sum_range_succ']
      simp only [catalan_zero, Nat.cast_one, zero_add, pow_one, one_mul]
      ring
    set F := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => ¬ p.1 + p.2 < m)
    have hrem_eq : approxPoly (m + 1) w ^ 2 - (1 - 4 * w) =
        4 * ∑ p ∈ F, (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2) := by
      rw [hexpand, hS2, hsplit, hlow_eq]
      ring
    rw [hrem_eq]
    constructor
    · have hmem0 : ((0 : ℕ), m) ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      have hterm_pos : 0 < (catalan 0 * catalan m : ℝ) * w ^ (0 + m + 2) := by
        have hc0 : (0 : ℝ) < (catalan 0 : ℝ) := by exact_mod_cast catalan_pos_all 0
        have hcm : (0 : ℝ) < (catalan m : ℝ) := by exact_mod_cast catalan_pos_all m
        positivity
      have hsum_ge : (catalan 0 * catalan m : ℝ) * w ^ (0 + m + 2) ≤
          ∑ p ∈ F, (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2) :=
        Finset.single_le_sum
          (f := fun p : ℕ × ℕ => (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2))
          (fun p _ => by positivity) hmem0
      linarith
    · have hterm_le : ∀ p ∈ F,
          (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2) ≤
            (catalan p.1 * catalan p.2 : ℝ) * w ^ (m + 2) := by
        intro p hp
        have hnotlt : ¬ p.1 + p.2 < m := (Finset.mem_filter.mp hp).2
        have hwpow : w ^ (p.1 + p.2 + 2) ≤ w ^ (m + 2) :=
          pow_le_pow_of_le_one (le_of_lt hw0) hw1 (by omega)
        exact mul_le_mul_of_nonneg_left hwpow (by positivity)
      have hsum_le1 : ∑ p ∈ F, (catalan p.1 * catalan p.2 : ℝ) * w ^ (p.1 + p.2 + 2) ≤
          ∑ p ∈ F, (catalan p.1 * catalan p.2 : ℝ) * w ^ (m + 2) :=
        Finset.sum_le_sum hterm_le
      have hsum_le2 : ∑ p ∈ F, (catalan p.1 * catalan p.2 : ℝ) * w ^ (m + 2) ≤
          ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
            (catalan p.1 * catalan p.2 : ℝ) * w ^ (m + 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have hsum_eq : ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
          (catalan p.1 * catalan p.2 : ℝ) * w ^ (m + 2) =
          (∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), (catalan p.1 * catalan p.2 : ℝ)) *
            w ^ (m + 2) := (Finset.sum_mul _ _ _).symm
      dsimp only [errBoundConst]
      have hw_pos : 0 < w ^ (m + 2) := by positivity
      have hexp_m : w ^ (m + 1 + 1) = w ^ (m + 2) := rfl
      rw [hexp_m]
      linarith

private lemma floor_ten_mul_sub_div_nine {V : ℕ} (hV : 0 < V) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ⌊((10 * (V : ℝ) - δ) / 9)⌋₊ % 10 = OMA.S_oeis_a060011.digitalRoot V := by
  set q0 : ℕ := (V - 1) / 9
  set d : ℕ := (V - 1) % 9 + 1
  have hd_def : OMA.S_oeis_a060011.digitalRoot V = d := by
    rw [OMA.S_oeis_a060011.digitalRoot, if_neg (by omega)]
  have hd_ge1 : 1 ≤ d := by omega
  have hd_le9 : d ≤ 9 := by
    have hlt : (V - 1) % 9 < 9 := Nat.mod_lt _ (by omega)
    omega
  have hV_eq : V = 9 * q0 + d := by
    have hdiv := Nat.div_add_mod (V - 1) 9
    omega
  set M : ℕ := 10 * q0 + d
  have hval_eq : (10 * (V : ℝ) - δ) / 9 = (M : ℝ) + ((d : ℝ) - δ) / 9 := by
    rw [hV_eq]
    dsimp only [M]
    push_cast
    ring
  have hd_real_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
  have hd_real_le9 : (d : ℝ) ≤ 9 := by exact_mod_cast hd_le9
  have hfrac_nonneg : 0 ≤ ((d : ℝ) - δ) / 9 := by linarith
  have hfrac_lt1 : ((d : ℝ) - δ) / 9 < 1 := by linarith
  have hfloor : ⌊((10 * (V : ℝ) - δ) / 9)⌋₊ = M := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by linarith, by linarith⟩
  rw [hfloor, hd_def]
  dsimp only [M]
  omega

private lemma repeatsInBlock_blockDigit (k : ℕ) :
    OMA.S_oeis_a060011.repeatsInBlock k (OMA.S_oeis_a060011.blockDigit k) := by
  intro q hq3
  obtain ⟨B, hB⟩ := exists_nat_gt (errBoundConst k)
  refine ⟨q * (2 * k + B + 2), fun n hn r hqr_lo hqr_hi => ?_⟩
  have hr_ge : 2 * k + 1 ≤ r := by nlinarith
  have hr_add_le : r + (B + 2) ≤ n := by nlinarith
  have hnr_ge : B + 2 ≤ n - r := by omega
  have hn_ge2 : 2 ≤ n := by omega
  set s : ℕ := r - (2 * k + 1)
  have hr_eq : r = 2 * k + 1 + s := by omega
  set V : ℕ := 25 ^ k * 10 ^ s * scaledNum k n
  have hV_pos : 0 < V := by
    have hch : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
    have hsc : (2 * k).choose k ≤ scaledNum k n := scaledNum_ge_choose k n
    have h1 : 0 < scaledNum k n := by omega
    positivity
  have hV_dr : OMA.S_oeis_a060011.digitalRoot V = OMA.S_oeis_a060011.blockDigit k := by
    rw [OMA.S_oeis_a060011.blockDigit]
    apply digitalRoot_eq_of_mod_nine hV_pos
    · have hch : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
      positivity
    · rw [← ZMod.natCast_eq_natCast_iff']
      dsimp only [V]
      push_cast
      rw [scaledNum_zmod9 k n]
      have h25 : (25 : ZMod 9) = 7 := by decide
      have h10 : (10 : ZMod 9) = 1 := by decide
      rw [h25, h10, one_pow, mul_one]
      ring
  set w : ℝ := 1 / (4 * (10 : ℝ) ^ n)
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by
    dsimp only [w]
    have h10n : (1 : ℝ) ≤ (10 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h1m4w : 1 - 1 / (10 : ℝ) ^ n = 1 - 4 * w := by
    dsimp only [w]
    field_simp
  have h10n_ge100 : (100 : ℝ) ≤ (10 : ℝ) ^ n := by
    calc (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
      _ ≤ (10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_ge2
  have h4w_le : 4 * w ≤ 1 / 100 := by
    have h4w_eq : 4 * w = 1 / (10 : ℝ) ^ n := by dsimp only [w]; field_simp
    rw [h4w_eq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h10n_ge100
  have hsq_nonneg : 0 ≤ 1 - 4 * w := by linarith
  have hsqrt_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 4 * w) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hap_pos : 0 < approxPoly k w := by
    have hcast := scaledNum_cast_eq_approxPoly k n
    have hch : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
    have hsc : 0 < (scaledNum k n : ℝ) := by
      have : 0 < scaledNum k n := lt_of_lt_of_le hch (scaledNum_ge_choose k n)
      positivity
    have hfac : 0 < (4 : ℝ) ^ k * (10 : ℝ) ^ (k * n) := by positivity
    nlinarith
  obtain ⟨hdiff_sq_pos, hdiff_sq_le⟩ := approxPoly_sq_bounds k hw0 hw1
  have hsq_sqrt : Real.sqrt (1 - 4 * w) ^ 2 = 1 - 4 * w := Real.sq_sqrt hsq_nonneg
  have hprod_eq :
      (approxPoly k w - Real.sqrt (1 - 4 * w)) *
        (approxPoly k w + Real.sqrt (1 - 4 * w)) =
      approxPoly k w ^ 2 - (1 - 4 * w) := by
    calc (approxPoly k w - Real.sqrt (1 - 4 * w)) *
          (approxPoly k w + Real.sqrt (1 - 4 * w))
        = approxPoly k w ^ 2 - Real.sqrt (1 - 4 * w) ^ 2 := by ring
      _ = approxPoly k w ^ 2 - (1 - 4 * w) := by rw [hsq_sqrt]
  have hsum_pos : 0 < approxPoly k w + Real.sqrt (1 - 4 * w) := by linarith
  have hap_sub_pos : 0 < approxPoly k w - Real.sqrt (1 - 4 * w) := by nlinarith
  have hsum_gt1 : 1 < approxPoly k w + Real.sqrt (1 - 4 * w) := by linarith
  have hap_sub_le : approxPoly k w - Real.sqrt (1 - 4 * w) ≤ errBoundConst k * w ^ (k + 1) := by
    nlinarith
  have h10V_eq : (10 : ℝ) ^ (k * n + r) * approxPoly k w = 10 * (V : ℝ) := by
    dsimp only [V]
    push_cast
    rw [scaledNum_cast_eq_approxPoly k n]
    have h25_4 : (25 : ℝ) ^ k * (4 : ℝ) ^ k = (10 : ℝ) ^ (2 * k) := by
      rw [← mul_pow, show (25 : ℝ) * 4 = 10 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k]
    have hexp : (10 : ℝ) ^ (k * n + r) =
        10 * (10 : ℝ) ^ (2 * k) * (10 : ℝ) ^ s * (10 : ℝ) ^ (k * n) := by
      rw [hr_eq]
      calc (10 : ℝ) ^ (k * n + (2 * k + 1 + s))
          = (10 : ℝ) ^ 1 * (10 : ℝ) ^ (2 * k) * (10 : ℝ) ^ s * (10 : ℝ) ^ (k * n) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1
            omega
        _ = 10 * (10 : ℝ) ^ (2 * k) * (10 : ℝ) ^ s * (10 : ℝ) ^ (k * n) := by rw [pow_one]
    calc (10 : ℝ) ^ (k * n + r) * approxPoly k w
        = 10 * (10 : ℝ) ^ (2 * k) * (10 : ℝ) ^ s * (10 : ℝ) ^ (k * n) * approxPoly k w := by
          rw [hexp]
      _ = 10 * ((25 : ℝ) ^ k * (4 : ℝ) ^ k) * (10 : ℝ) ^ s * (10 : ℝ) ^ (k * n) *
            approxPoly k w := by rw [← h25_4]
      _ = 10 * ((25 : ℝ) ^ k * (10 : ℝ) ^ s *
            ((4 : ℝ) ^ k * (10 : ℝ) ^ (k * n) * approxPoly k w)) := by ring
  set δ : ℝ := (10 : ℝ) ^ (k * n + r) * (approxPoly k w - Real.sqrt (1 - 4 * w))
  have hδ0 : 0 < δ := by positivity
  have hw_le_inv10 : w ≤ 1 / (10 : ℝ) ^ n := by
    dsimp only [w]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [ one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (n := n) ])
  have hr_le_n : r ≤ n := by nlinarith
  have hpow_prod : (10 : ℝ) ^ (k * n + r) * w ^ (k + 1) ≤ 1 / (10 : ℝ) ^ (n - r) := by
    have hw_pow : w ^ (k + 1) ≤ (1 / (10 : ℝ) ^ n) ^ (k + 1) :=
      pow_le_pow_left₀ (le_of_lt hw0) hw_le_inv10 (k + 1)
    have hrhs_pow : (1 / (10 : ℝ) ^ n) ^ (k + 1) = 1 / (10 : ℝ) ^ ((k + 1) * n) := by
      rw [one_div_pow, ← pow_mul, mul_comm n (k + 1)]
    rw [hrhs_pow] at hw_pow
    have hmul := mul_le_mul_of_nonneg_left hw_pow (by positivity : 0 ≤ (10 : ℝ) ^ (k * n + r))
    have hrel : (10 : ℝ) ^ ((k + 1) * n) = (10 : ℝ) ^ (k * n + r) * (10 : ℝ) ^ (n - r) := by
      rw [← pow_add, add_mul, one_mul]
      congr 1
      omega
    have hquot : (10 : ℝ) ^ (k * n + r) * (1 / (10 : ℝ) ^ ((k + 1) * n)) =
        1 / (10 : ℝ) ^ (n - r) := by
      rw [hrel]
      field_simp
    linarith
  have h10_gt_nat : ∀ m : ℕ, (m : ℝ) + 1 ≤ (10 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      push_cast
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have h10nr_gt : (B : ℝ) + 1 ≤ (10 : ℝ) ^ (n - r) := by
    calc (B : ℝ) + 1 ≤ ((n - r : ℕ) : ℝ) + 1 := by
          have : B ≤ n - r := by omega
          exact_mod_cast Nat.add_le_add_right this 1
      _ ≤ (10 : ℝ) ^ (n - r) := h10_gt_nat (n - r)
  have herr_nonneg : 0 < errBoundConst k := by
    dsimp only [errBoundConst]
    have hsum_nn : 0 ≤ ∑ p ∈ Finset.range k ×ˢ Finset.range k, (catalan p.1 * catalan p.2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hδ1 : δ < 1 := by
    have h1 : δ ≤ (10 : ℝ) ^ (k * n + r) * (errBoundConst k * w ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left hap_sub_le (by positivity)
    have h2 : (10 : ℝ) ^ (k * n + r) * (errBoundConst k * w ^ (k + 1)) =
        errBoundConst k * ((10 : ℝ) ^ (k * n + r) * w ^ (k + 1)) := by ring
    have h3 : errBoundConst k * ((10 : ℝ) ^ (k * n + r) * w ^ (k + 1)) ≤
        errBoundConst k * (1 / (10 : ℝ) ^ (n - r)) :=
      mul_le_mul_of_nonneg_left hpow_prod (le_of_lt herr_nonneg)
    have h4 : errBoundConst k < (10 : ℝ) ^ (n - r) := by linarith
    have h5 : errBoundConst k * (1 / (10 : ℝ) ^ (n - r)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      exact h4
    linarith
  have hbala_eq : (10 : ℝ) ^ (k * n + r) * OMA.S_oeis_a060011.bala n =
      (10 * (V : ℝ) - δ) / 9 := by
    dsimp only [OMA.S_oeis_a060011.bala, δ]
    rw [h1m4w]
    linear_combination h10V_eq / 9
  rw [OMA.S_oeis_a060011.decimalDigit, hbala_eq, floor_ten_mul_sub_div_nine hV_pos hδ0 hδ1, hV_dr]

theorem OMA.solution : type_of% @OMA.S_oeis_a060011.main :=
  fun k => ⟨repeatsInBlock_blockDigit k, blockDigit_eq_catalan_trisect k⟩
