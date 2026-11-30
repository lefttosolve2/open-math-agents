import OMAStatements.S_oeis_a022344

namespace A022344Proof
open OMA.S_oeis_a022344
open Real (goldenRatio goldenConj)

private theorem abs_zpow_real (x : ℝ) (k : ℤ) : |x ^ k| = |x| ^ k := by
  cases k with
  | ofNat n => simp [abs_pow]
  | negSucc n => simp [abs_pow]

private theorem fibExt_isFibSeq (a b : ℤ) : IsFibSeq (fibExt a b) := by
  intro i
  cases i with
  | ofNat k =>
      change fibNat a b (k + 2) = fibNat a b (k + 1) + fibNat a b k
      rfl
  | negSucc k =>
      match k with
      | 0 =>
          change fibNat a b 1 = fibNat a b 0 + fibNeg a b 0
          simp [fibNat, fibNeg]
      | 1 =>
          change fibNat a b 0 = fibNeg a b 0 + fibNeg a b 1
          simp [fibNat, fibNeg]
          ring
      | k + 2 =>
          change fibNeg a b k = fibNeg a b (k + 1) + fibNeg a b (k + 2)
          simp [fibNeg]

private theorem wythoffRow_isFibSeq (n : ℕ) : IsFibSeq (wythoffRow n) :=
  fibExt_isFibSeq _ _

private theorem fibSeq_unique {F G : ℤ → ℤ} (hF : IsFibSeq F) (hG : IsFibSeq G)
    (h0 : F 0 = G 0) (h1 : F 1 = G 1) : ∀ k : ℤ, F k = G k := by
  have hpos : ∀ n : ℕ, F (n : ℤ) = G (n : ℤ) ∧ F (n + 1 : ℤ) = G (n + 1 : ℤ) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have hF2 := hF (n : ℤ)
        have hG2 := hG (n : ℤ)
        have e1 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
        rw [e1, hF2, hG2, ih.1, ih.2]
  have hneg : ∀ n : ℕ, F (-(n : ℤ)) = G (-(n : ℤ)) ∧ F (1 - (n : ℤ)) = G (1 - (n : ℤ)) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
        have hF2 := hF (-(n + 1 : ℤ))
        have hG2 := hG (-(n + 1 : ℤ))
        have e1 : -(n + 1 : ℤ) + 2 = 1 - (n : ℤ) := by ring
        have e2 : -(n + 1 : ℤ) + 1 = -(n : ℤ) := by ring
        rw [e1, e2] at hF2 hG2
        have eq1 : F (-(n + 1 : ℤ)) = G (-(n + 1 : ℤ)) := by linarith [ih.1, ih.2]
        refine ⟨by simpa using eq1, ?_⟩
        have e3 : (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) := by push_cast; ring
        rw [e3]
        exact ih.1
  intro k
  cases k with
  | ofNat n => exact (hpos n).1
  | negSucc n =>
      have e : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [e]
      exact (hneg (n + 1)).1

private noncomputable def alpha (F : ℤ → ℤ) : ℝ :=
  ((F 1 : ℝ) - goldenConj * (F 0 : ℝ)) / Real.sqrt 5

private noncomputable def beta (F : ℤ → ℤ) : ℝ :=
  (goldenRatio * (F 0 : ℝ) - (F 1 : ℝ)) / Real.sqrt 5

private theorem phi_zpow_rec (k : ℤ) :
    goldenRatio ^ (k + 2) = goldenRatio ^ (k + 1) + goldenRatio ^ k := by
  have hne : goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  rw [zpow_add₀ hne k 2, zpow_add₀ hne k 1, zpow_one]
  change goldenRatio ^ k * goldenRatio ^ (2 : ℕ) = goldenRatio ^ k * goldenRatio + goldenRatio ^ k
  rw [Real.goldenRatio_sq]
  ring

private theorem psi_zpow_rec (k : ℤ) :
    goldenConj ^ (k + 2) = goldenConj ^ (k + 1) + goldenConj ^ k := by
  have hne : goldenConj ≠ 0 := Real.goldenConj_ne_zero
  rw [zpow_add₀ hne k 2, zpow_add₀ hne k 1, zpow_one]
  change goldenConj ^ k * goldenConj ^ (2 : ℕ) = goldenConj ^ k * goldenConj + goldenConj ^ k
  rw [Real.goldenConj_sq]
  ring

private theorem binet {F : ℤ → ℤ} (hF : IsFibSeq F) :
    ∀ k : ℤ, (F k : ℝ) = alpha F * goldenRatio ^ k + beta F * goldenConj ^ k := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hdiff : goldenRatio - goldenConj = Real.sqrt 5 := Real.goldenRatio_sub_goldenConj
  have h0 : (F 0 : ℝ) = alpha F * goldenRatio ^ (0 : ℤ) + beta F * goldenConj ^ (0 : ℤ) := by
    simp only [zpow_zero, mul_one, alpha, beta]
    field_simp [hs5]
    rw [← hdiff]; ring
  have h1 : (F 1 : ℝ) = alpha F * goldenRatio ^ (1 : ℤ) + beta F * goldenConj ^ (1 : ℤ) := by
    simp only [zpow_one, alpha, beta]
    field_simp [hs5]
    rw [← hdiff]; ring
  have hpos : ∀ n : ℕ,
      (F (n : ℤ) : ℝ) = alpha F * goldenRatio ^ (n : ℤ) + beta F * goldenConj ^ (n : ℤ) ∧
      (F ((n : ℤ) + 1) : ℝ) = alpha F * goldenRatio ^ ((n : ℤ) + 1) + beta F * goldenConj ^ ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ n ih =>
        refine ⟨by simpa [Nat.cast_succ] using ih.2, ?_⟩
        have hrec : (F ((n : ℤ) + 2) : ℝ) = (F ((n : ℤ) + 1) : ℝ) + (F (n : ℤ) : ℝ) := by
          exact_mod_cast hF (n : ℤ)
        have e : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
        rw [e, hrec, ih.1, ih.2, phi_zpow_rec, psi_zpow_rec]
        ring
  have hneg : ∀ n : ℕ,
      (F (-(n : ℤ)) : ℝ) = alpha F * goldenRatio ^ (-(n : ℤ)) + beta F * goldenConj ^ (-(n : ℤ)) ∧
      (F (1 - (n : ℤ)) : ℝ) = alpha F * goldenRatio ^ (1 - (n : ℤ)) + beta F * goldenConj ^ (1 - (n : ℤ)) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
        have hrec : (F (-(n + 1 : ℤ) + 2) : ℝ) =
            (F (-(n + 1 : ℤ) + 1) : ℝ) + (F (-(n + 1 : ℤ)) : ℝ) := by
          exact_mod_cast hF (-(n + 1 : ℤ))
        have e1 : -(n + 1 : ℤ) + 2 = 1 - (n : ℤ) := by ring
        have e2 : -(n + 1 : ℤ) + 1 = -(n : ℤ) := by ring
        have hp := phi_zpow_rec (-(n + 1 : ℤ))
        have hq := psi_zpow_rec (-(n + 1 : ℤ))
        rw [e1, e2] at hrec hp hq
        have eq1 : (F (-(n + 1 : ℤ)) : ℝ) =
            alpha F * goldenRatio ^ (-(n + 1 : ℤ)) + beta F * goldenConj ^ (-(n + 1 : ℤ)) := by
          have hsub : (F (-(n + 1 : ℤ)) : ℝ) = (F (1 - (n : ℤ)) : ℝ) - (F (-(n : ℤ)) : ℝ) := by linarith
          rw [hsub, ih.2, ih.1, hp, hq]
          ring
        refine ⟨by simpa [Nat.cast_succ] using eq1, ?_⟩
        have e3 : (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) := by push_cast; ring
        rw [e3]
        exact ih.1
  intro k
  cases k with
  | ofNat n => exact (hpos n).1
  | negSucc n =>
      have e : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [e]
      exact (hneg (n + 1)).1

private theorem alpha_pos {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) :
    0 < alpha F := by
  obtain ⟨I, hI⟩ := hpos
  have h0 : (0 : ℝ) < (F I : ℝ) := by exact_mod_cast hI I (le_refl I)
  have h1 : (0 : ℝ) < (F (I + 1) : ℝ) := by exact_mod_cast hI (I + 1) (by omega)
  have hcomb : (F (I + 1) : ℝ) - goldenConj * (F I : ℝ) =
      alpha F * goldenRatio ^ I * Real.sqrt 5 := by
    rw [binet hF (I + 1), binet hF I,
      zpow_add₀ Real.goldenRatio_ne_zero I 1, zpow_add₀ Real.goldenConj_ne_zero I 1,
      zpow_one, zpow_one, ← Real.goldenRatio_sub_goldenConj]
    ring
  have hpsi : goldenConj < 0 := Real.goldenConj_neg
  have hpos_lhs : 0 < (F (I + 1) : ℝ) - goldenConj * (F I : ℝ) := by nlinarith
  have hden : 0 < goldenRatio ^ I * Real.sqrt 5 :=
    mul_pos (zpow_pos Real.goldenRatio_pos I) (by positivity)
  nlinarith

private theorem beta_ne_zero {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) :
    beta F ≠ 0 := by
  intro hb
  have hnum : goldenRatio * (F 0 : ℝ) - (F 1 : ℝ) = 0 := by
    unfold beta at hb
    have hs5 : Real.sqrt 5 ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp hb).resolve_right hs5
  by_cases h0 : F 0 = 0
  · have h1r : (F 1 : ℝ) = 0 := by
      have h0r : (F 0 : ℝ) = 0 := by exact_mod_cast h0
      rw [h0r, mul_zero, zero_sub] at hnum
      linarith
    have h1 : F 1 = 0 := by exact_mod_cast h1r
    have ha := alpha_pos hF hpos
    unfold alpha at ha
    simp [h0, h1] at ha
  · refine Real.goldenRatio_irrational ⟨(F 1 : ℚ) / (F 0 : ℚ), ?_⟩
    push_cast
    have h0r : (F 0 : ℝ) ≠ 0 := by exact_mod_cast h0
    rw [div_eq_iff h0r]
    linarith

private noncomputable def delta (F : ℤ → ℤ) (k : ℤ) : ℝ :=
  (F (k + 1) : ℝ) - goldenRatio * (F k : ℝ)

private theorem delta_eq {F : ℤ → ℤ} (hF : IsFibSeq F) (k : ℤ) :
    delta F k = -Real.sqrt 5 * beta F * goldenConj ^ k := by
  unfold delta
  rw [binet hF (k + 1), binet hF k,
    zpow_add₀ Real.goldenRatio_ne_zero k 1, zpow_add₀ Real.goldenConj_ne_zero k 1,
    zpow_one, zpow_one, ← Real.goldenRatio_sub_goldenConj]
  ring

private theorem delta_step {F : ℤ → ℤ} (hF : IsFibSeq F) (k : ℤ) :
    delta F (k + 1) = goldenConj * delta F k := by
  rw [delta_eq hF (k + 1), delta_eq hF k, zpow_add₀ Real.goldenConj_ne_zero k 1, zpow_one]
  ring

private theorem delta_shift2 {F : ℤ → ℤ} (hF : IsFibSeq F) (k m : ℤ) :
    delta F (k + 2 * m) = (goldenRatio ^ 2) ^ (-m) * delta F k := by
  rw [delta_eq hF (k + 2 * m), delta_eq hF k, zpow_add₀ Real.goldenConj_ne_zero k (2 * m)]
  have h1 : goldenConj ^ (2 * m) = (goldenRatio ^ 2) ^ (-m) := by
    rw [zpow_mul, zpow_two]
    have hsq : goldenConj * goldenConj = (goldenRatio ^ 2)⁻¹ := by
      have hi : goldenConj = -goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
      rw [hi]
      field_simp [Real.goldenRatio_ne_zero]
    rw [hsq, inv_zpow, zpow_neg]
  rw [h1]
  ring

private theorem pow_gt_of_one_lt {r : ℝ} (hr : 1 < r) (y : ℝ) : ∃ n : ℕ, y < r ^ n := by
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        push_cast
        have hpos : 0 < r - 1 := by linarith
        have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have h1 : r ^ (n + 1) = r ^ n * r := pow_succ r n
        rw [h1]
        have h2 : (1 + (n : ℝ) * (r - 1)) * r ≤ r ^ n * r :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have h3 : 1 + ((n : ℝ) + 1) * (r - 1) ≤ (1 + (n : ℝ) * (r - 1)) * r := by
          have : (1 + (n : ℝ) * (r - 1)) * r - (1 + ((n : ℝ) + 1) * (r - 1)) =
              (n : ℝ) * (r - 1) ^ 2 := by ring
          nlinarith [sq_nonneg (r - 1)]
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - 1) / (r - 1))
  refine ⟨n, ?_⟩
  have hpos : 0 < r - 1 := by linarith
  have h2 : y - 1 < (n : ℝ) * (r - 1) := (div_lt_iff₀ hpos).mp hn
  linarith [hbern n]

private theorem exists_zpow_bracket {r y : ℝ} (hr : 1 < r) (hy : 0 < y) :
    ∃ m : ℤ, r ^ m ≤ y ∧ y < r ^ (m + 1) := by
  have hrpos : 0 < r := by linarith
  have hrne : r ≠ 0 := ne_of_gt hrpos
  by_cases h1 : 1 ≤ y
  · classical
    have hex := pow_gt_of_one_lt hr y
    let n := Nat.find hex
    have hn_gt : y < r ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      rw [this, pow_zero] at hn_gt
      linarith
    have hprev : ¬ (y < r ^ (n - 1)) := Nat.find_min hex (by omega)
    refine ⟨(n - 1 : ℕ), ?_, ?_⟩
    · exact_mod_cast le_of_not_gt hprev
    · have : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      rw [this]
      exact_mod_cast hn_gt
  · push Not at h1
    have hinv : 1 < y⁻¹ := (one_lt_inv₀ hy).mpr h1
    classical
    have hex := pow_gt_of_one_lt hr y⁻¹
    let n := Nat.find hex
    have hn_gt : y⁻¹ < r ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      rw [this, pow_zero] at hn_gt
      linarith
    have hprev : r ^ (n - 1) ≤ y⁻¹ := le_of_not_gt (Nat.find_min hex (by omega))
    by_cases heq : r ^ (n - 1) = y⁻¹
    · refine ⟨-((n - 1 : ℕ) : ℤ), ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast, heq, inv_inv]
      · rw [zpow_add₀ hrne, zpow_neg, zpow_natCast, zpow_one, heq, inv_inv]
        nlinarith
    · have hlt : r ^ (n - 1) < y⁻¹ := lt_of_le_of_ne hprev heq
      refine ⟨-(n : ℤ), ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast]
        have : (r ^ n)⁻¹ < (y⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hy) hn_gt
        rw [inv_inv] at this
        exact le_of_lt this
      · have e : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by omega
        rw [e, zpow_neg, zpow_natCast]
        have hposp : 0 < r ^ (n - 1) := pow_pos hrpos (n - 1)
        have : (y⁻¹)⁻¹ < (r ^ (n - 1))⁻¹ := inv_strictAnti₀ hposp hlt
        rwa [inv_inv] at this

private theorem exists_delta_in_interval {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) :
    ∃ k : ℤ, goldenRatio⁻¹ < delta F k ∧ delta F k < goldenRatio := by
  have hd0 : delta F 0 ≠ 0 := by
    rw [delta_eq hF 0, zpow_zero, mul_one]
    have hs5 : Real.sqrt 5 ≠ 0 := by positivity
    exact mul_ne_zero (neg_ne_zero.mpr hs5) (beta_ne_zero hF hpos)
  have hex_pos : ∃ k0 : ℤ, 0 < delta F k0 := by
    rcases lt_or_gt_of_ne hd0 with hlt | hgt
    · refine ⟨1, ?_⟩
      rw [show (1 : ℤ) = 0 + 1 by rfl, delta_step hF 0]
      exact mul_pos_of_neg_of_neg Real.goldenConj_neg hlt
    · exact ⟨0, hgt⟩
  obtain ⟨k0, hk0⟩ := hex_pos
  have hr : 1 < goldenRatio ^ 2 := by
    have h1 := Real.one_lt_goldenRatio
    nlinarith
  have hy : 0 < goldenRatio * delta F k0 := mul_pos Real.goldenRatio_pos hk0
  obtain ⟨m, hm1, hm2⟩ := exists_zpow_bracket hr hy
  refine ⟨k0 + 2 * m, ?_, ?_⟩
  · have hge : goldenRatio⁻¹ ≤ delta F (k0 + 2 * m) := by
      rw [delta_shift2 hF k0 m, zpow_neg]
      have hpm : 0 < (goldenRatio ^ 2) ^ m := zpow_pos (by positivity) m
      have hphi_pos := Real.goldenRatio_pos
      have hphi_ne := Real.goldenRatio_ne_zero
      have hmul : goldenRatio⁻¹ * (goldenRatio ^ 2) ^ m ≤ delta F k0 := by
        have := mul_le_mul_of_nonneg_left hm1 (inv_nonneg.mpr (le_of_lt hphi_pos))
        rwa [← mul_assoc, inv_mul_cancel₀ hphi_ne, one_mul] at this
      have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hpm))
      have hne : (goldenRatio ^ 2) ^ m ≠ 0 := ne_of_gt hpm
      calc goldenRatio⁻¹ = ((goldenRatio ^ 2) ^ m)⁻¹ * (goldenRatio⁻¹ * (goldenRatio ^ 2) ^ m) := by
            field_simp [hne]
        _ ≤ ((goldenRatio ^ 2) ^ m)⁻¹ * delta F k0 := this
    refine lt_of_le_of_ne hge ?_
    intro heq
    have hinv : goldenRatio⁻¹ = goldenRatio - 1 := by
      linarith [Real.inv_goldenRatio, Real.one_sub_goldenConj]
    have heq' : (F (k0 + 2 * m + 1) : ℝ) - goldenRatio * (F (k0 + 2 * m) : ℝ) = goldenRatio - 1 := by
      unfold delta at heq
      linarith
    have hmul_eq :
        goldenRatio * ((F (k0 + 2 * m) + 1 : ℤ) : ℝ) = ((F (k0 + 2 * m + 1) + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    by_cases hz : F (k0 + 2 * m) + 1 = 0
    · have hz1r : ((F (k0 + 2 * m + 1) + 1 : ℤ) : ℝ) = 0 := by
        have hzr : ((F (k0 + 2 * m) + 1 : ℤ) : ℝ) = 0 := by exact_mod_cast hz
        rw [hzr, mul_zero] at hmul_eq
        exact hmul_eq.symm
      have hz1 : F (k0 + 2 * m + 1) + 1 = 0 := by exact_mod_cast hz1r
      have hk_eq : F (k0 + 2 * m) = -1 := by omega
      have hk1_eq : F (k0 + 2 * m + 1) = -1 := by omega
      have hcomb : (F (k0 + 2 * m + 1) : ℝ) - goldenConj * (F (k0 + 2 * m) : ℝ) =
          alpha F * goldenRatio ^ (k0 + 2 * m) * Real.sqrt 5 := by
        rw [binet hF (k0 + 2 * m + 1), binet hF (k0 + 2 * m),
          zpow_add₀ Real.goldenRatio_ne_zero _ 1, zpow_add₀ Real.goldenConj_ne_zero _ 1,
          zpow_one, zpow_one, ← Real.goldenRatio_sub_goldenConj]
        ring
      rw [hk_eq, hk1_eq] at hcomb
      have hneg_lhs : ((-1 : ℤ) : ℝ) - goldenConj * ((-1 : ℤ) : ℝ) < 0 := by
        push_cast; linarith [Real.goldenConj_neg]
      have hpos_rhs : 0 < alpha F * goldenRatio ^ (k0 + 2 * m) * Real.sqrt 5 :=
        mul_pos (mul_pos (alpha_pos hF hpos) (zpow_pos Real.goldenRatio_pos _)) (by positivity)
      linarith
    · refine Real.goldenRatio_irrational
        ⟨((F (k0 + 2 * m + 1) + 1 : ℤ) : ℚ) / ((F (k0 + 2 * m) + 1 : ℤ) : ℚ), ?_⟩
      push_cast
      have hzr : ((F (k0 + 2 * m) + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hz
      push_cast at hzr hmul_eq
      rw [div_eq_iff hzr]
      linarith
  · rw [delta_shift2 hF k0 m, zpow_neg]
    have hpm : 0 < (goldenRatio ^ 2) ^ m := zpow_pos (by positivity) m
    have hne : (goldenRatio ^ 2) ^ m ≠ 0 := ne_of_gt hpm
    have hphi_pos := Real.goldenRatio_pos
    have hpow : (goldenRatio ^ 2) ^ (m + 1) = (goldenRatio ^ 2) ^ m * goldenRatio ^ 2 := by
      rw [zpow_add₀ (by positivity), zpow_one]
    rw [hpow] at hm2
    have hmul : delta F k0 < (goldenRatio ^ 2) ^ m * goldenRatio := by
      have : goldenRatio * delta F k0 < goldenRatio * ((goldenRatio ^ 2) ^ m * goldenRatio) := by
        linarith
      exact lt_of_mul_lt_mul_left this (le_of_lt hphi_pos)
    calc ((goldenRatio ^ 2) ^ m)⁻¹ * delta F k0
        < ((goldenRatio ^ 2) ^ m)⁻¹ * ((goldenRatio ^ 2) ^ m * goldenRatio) :=
          mul_lt_mul_of_pos_left hmul (inv_pos.mpr hpm)
      _ = goldenRatio := by field_simp [hne]

private theorem delta_in_interval_unique {F : ℤ → ℤ} (hF : IsFibSeq F) {k1 k2 : ℤ}
    (h1 : goldenRatio⁻¹ < delta F k1 ∧ delta F k1 < goldenRatio)
    (h2 : goldenRatio⁻¹ < delta F k2 ∧ delta F k2 < goldenRatio) :
    k1 = k2 := by
  have h1pos : 0 < delta F k1 := lt_trans (inv_pos.mpr Real.goldenRatio_pos) h1.1
  have h2pos : 0 < delta F k2 := lt_trans (inv_pos.mpr Real.goldenRatio_pos) h2.1
  have hratio : delta F k2 = goldenConj ^ (k2 - k1) * delta F k1 := by
    rw [delta_eq hF k2, delta_eq hF k1,
      show k2 = k1 + (k2 - k1) by ring, zpow_add₀ Real.goldenConj_ne_zero]
    ring
  have hpsi_pow_pos : 0 < goldenConj ^ (k2 - k1) := by nlinarith
  have hphi_pos := Real.goldenRatio_pos
  have h1lt : 1 < goldenRatio := Real.one_lt_goldenRatio
  have hbound1 : (goldenRatio ^ 2)⁻¹ < goldenConj ^ (k2 - k1) := by
    have hlt : goldenRatio⁻¹ / goldenRatio < delta F k2 / delta F k1 := by
      rw [div_lt_div_iff₀ hphi_pos h1pos]
      nlinarith [h2.1, h1.2]
    have e1 : goldenRatio⁻¹ / goldenRatio = (goldenRatio ^ 2)⁻¹ := by
      field_simp [Real.goldenRatio_ne_zero]
    have e2 : delta F k2 / delta F k1 = goldenConj ^ (k2 - k1) := by
      rw [hratio, mul_div_cancel_right₀ _ (ne_of_gt h1pos)]
    linarith
  have hbound2 : goldenConj ^ (k2 - k1) < goldenRatio ^ 2 := by
    have hlt : delta F k2 / delta F k1 < goldenRatio / goldenRatio⁻¹ := by
      rw [div_lt_div_iff₀ h1pos (inv_pos.mpr hphi_pos)]
      nlinarith [h2.2, h1.1]
    have e1 : goldenRatio / goldenRatio⁻¹ = goldenRatio ^ 2 := by
      field_simp [Real.goldenRatio_ne_zero]
    have e2 : delta F k2 / delta F k1 = goldenConj ^ (k2 - k1) := by
      rw [hratio, mul_div_cancel_right₀ _ (ne_of_gt h1pos)]
    linarith
  have habs_eq : |goldenConj ^ (k2 - k1)| = goldenRatio ^ (-(k2 - k1)) := by
    rw [abs_zpow_real]
    have ha : |goldenConj| = goldenRatio⁻¹ := by
      rw [abs_of_neg Real.goldenConj_neg]
      linarith [Real.inv_goldenRatio]
    rw [ha, inv_zpow, zpow_neg]
  have hpow_eq : goldenConj ^ (k2 - k1) = goldenRatio ^ (-(k2 - k1)) := by
    rw [← abs_of_pos hpsi_pow_pos, habs_eq]
  rw [hpow_eq] at hbound1 hbound2
  have hnot_ge2 : ¬ (2 ≤ -(k2 - k1)) := by
    intro hge
    have hle : goldenRatio ^ (2 : ℤ) ≤ goldenRatio ^ (-(k2 - k1)) :=
      zpow_le_zpow_right₀ (le_of_lt h1lt) hge
    rw [zpow_ofNat] at hle
    linarith
  have hnot_le_neg2 : ¬ (-(k2 - k1) ≤ -2) := by
    intro hle
    have hle' : goldenRatio ^ (-(k2 - k1)) ≤ goldenRatio ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (le_of_lt h1lt) hle
    have hsq : goldenRatio ^ (-2 : ℤ) = (goldenRatio ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    rw [hsq] at hle'
    linarith
  have hcases : k2 - k1 = -1 ∨ k2 - k1 = 0 ∨ k2 - k1 = 1 := by omega
  rcases hcases with hm1 | h0 | hp1
  · rw [hm1, zpow_neg_one, Real.inv_goldenConj] at hpsi_pow_pos
    linarith
  · omega
  · rw [hp1, zpow_one] at hpsi_pow_pos
    linarith [Real.goldenConj_neg]

private theorem wythoffRow_delta_in_interval (n : ℕ) :
    goldenRatio⁻¹ < delta (wythoffRow n) 0 ∧ delta (wythoffRow n) 0 < goldenRatio := by
  have h0 : wythoffRow n 0 = (n : ℤ) := rfl
  have h1 : wythoffRow n 1 = ⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ := rfl
  have hfl1 : (⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * goldenRatio :=
    Int.floor_le _
  have hfl2 : ((n + 1 : ℕ) : ℝ) * goldenRatio < (⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hne : (⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ : ℝ) ≠ ((n + 1 : ℕ) : ℝ) * goldenRatio := by
    intro heq
    refine Real.goldenRatio_irrational
      ⟨(⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ : ℚ) / ((n + 1 : ℕ) : ℚ), ?_⟩
    push_cast
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hn1 heq
    rw [div_eq_iff hn1]
    linarith
  have hfl1_lt : (⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ : ℝ) < ((n + 1 : ℕ) : ℝ) * goldenRatio :=
    lt_of_le_of_ne hfl1 hne
  have hinv : goldenRatio⁻¹ = goldenRatio - 1 := by
    linarith [Real.inv_goldenRatio, Real.one_sub_goldenConj]
  unfold delta
  simp only [zero_add, h0, h1]
  push_cast at hfl1_lt hfl2 ⊢
  constructor <;> linarith

private theorem fibChar_step {F : ℤ → ℤ} (hF : IsFibSeq F) (k : ℤ) :
    F (k + 2) ^ 2 - F (k + 1) * F (k + 3) = -(F (k + 1) ^ 2 - F k * F (k + 2)) := by
  have h1 := hF k
  have h2 := hF (k + 1)
  have e : k + 1 + 2 = k + 3 := by ring
  have e' : k + 1 + 1 = k + 2 := by ring
  rw [e, e'] at h2
  rw [h2, h1]
  ring

private theorem fibChar_shift {F : ℤ → ℤ} (hF : IsFibSeq F) (s : ℤ) :
    fibChar (fun i => F (i + s)) = fibChar F := by
  have hinv : ∀ k : ℤ,
      (F (k + 1) ^ 2 - F k * F (k + 2)).natAbs = (F 1 ^ 2 - F 0 * F 2).natAbs := by
    have hpos : ∀ n : ℕ,
        (F ((n : ℤ) + 1) ^ 2 - F (n : ℤ) * F ((n : ℤ) + 2)).natAbs =
        (F 1 ^ 2 - F 0 * F 2).natAbs := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          have e1 : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
          have e2 : ((n + 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 3 := by push_cast; ring
          have e3 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
          rw [e1, e2, e3, fibChar_step hF (n : ℤ), Int.natAbs_neg, ih]
    have hneg : ∀ n : ℕ,
        (F (-(n : ℤ) + 1) ^ 2 - F (-(n : ℤ)) * F (-(n : ℤ) + 2)).natAbs =
        (F 1 ^ 2 - F 0 * F 2).natAbs := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          have hst := fibChar_step hF (-((n + 1 : ℕ) : ℤ))
          have e1 : -((n + 1 : ℕ) : ℤ) + 2 = -(n : ℤ) + 1 := by push_cast; ring
          have e2 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
          have e3 : -((n + 1 : ℕ) : ℤ) + 3 = -(n : ℤ) + 2 := by push_cast; ring
          have habs := congrArg Int.natAbs hst
          rw [Int.natAbs_neg] at habs
          rw [← habs, e1, e3, e2]
          exact ih
    intro k
    cases k with
    | ofNat n => exact hpos n
    | negSucc n =>
        have e : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by
          rw [Int.negSucc_eq]; push_cast; ring
        rw [e]
        exact hneg (n + 1)
  unfold fibChar
  dsimp only
  have e1 : (1 : ℤ) + s = s + 1 := by ring
  have e2 : (0 : ℤ) + s = s := by ring
  have e3 : (2 : ℤ) + s = s + 2 := by ring
  rw [e1, e2, e3]
  exact hinv s

private theorem fibChar_wythoff (n : ℕ) : fibChar (wythoffRow n) = a022344 n := by
  unfold fibChar a022344
  have h0 : wythoffRow n 0 = (n : ℤ) := rfl
  have h1 : wythoffRow n 1 = ⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ := rfl
  have h2 : wythoffRow n 2 = wythoffRow n 1 + wythoffRow n 0 := wythoffRow_isFibSeq n 0
  rw [h2, h0, h1]
  congr 1
  ring

private theorem exists_unique_row {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) :
    ∃! n : ℕ, AppearsInRow F n ∧ fibChar F = a022344 n := by
  obtain ⟨k, hk1, hk2⟩ := exists_delta_in_interval hF hpos
  have hfk_ge : 0 ≤ F k := by
    have hb := binet hF k
    have hd := delta_eq hF k
    have hs5 : 0 < Real.sqrt 5 := by positivity
    have hbeta : beta F * goldenConj ^ k = -(delta F k / Real.sqrt 5) := by
      rw [hd]; field_simp [ne_of_gt hs5]
    have ha : 0 < alpha F * goldenRatio ^ k :=
      mul_pos (alpha_pos hF hpos) (zpow_pos Real.goldenRatio_pos k)
    have hphi_lt_s5 : goldenRatio < Real.sqrt 5 := by
      have h1s5 : (1 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      unfold Real.goldenRatio
      linarith
    have hdiv : delta F k / Real.sqrt 5 < 1 := (div_lt_one hs5).mpr (lt_trans hk2 hphi_lt_s5)
    have hreal : (-1 : ℝ) < (F k : ℝ) := by
      rw [hb, hbeta]
      linarith
    have hint : (-1 : ℤ) < F k := by exact_mod_cast hreal
    omega
  let n : ℕ := (F k).toNat
  have hn_eq : (n : ℤ) = F k := Int.toNat_of_nonneg hfk_ge
  have hfk1_eq : F (k + 1) = ⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ := by
    symm
    rw [Int.floor_eq_iff]
    have hinv : goldenRatio⁻¹ = goldenRatio - 1 := by
      linarith [Real.inv_goldenRatio, Real.one_sub_goldenConj]
    unfold delta at hk1 hk2
    have hnr : (n : ℝ) = (F k : ℝ) := by exact_mod_cast hn_eq
    push_cast
    rw [hnr]
    constructor <;> linarith
  have happ : AppearsInRow F n := by
    refine ⟨k, ?_⟩
    have hshift : IsFibSeq (fun i => F (i + k)) := by
      intro i
      dsimp only
      have e1 : i + 2 + k = (i + k) + 2 := by ring
      have e2 : i + 1 + k = (i + k) + 1 := by ring
      rw [e1, e2]
      exact hF (i + k)
    exact fibSeq_unique hshift (wythoffRow_isFibSeq n)
      (by simpa [wythoffRow, fibExt, fibNat] using hn_eq.symm)
      (by simpa [wythoffRow, fibExt, fibNat, add_comm] using hfk1_eq)
  have hchar : fibChar F = a022344 n := by
    obtain ⟨s, hs⟩ := happ
    have h1 := fibChar_shift hF s
    have h2 : (fun i => F (i + s)) = wythoffRow n := funext hs
    rw [← h1, h2, fibChar_wythoff n]
  refine ⟨n, ⟨happ, hchar⟩, ?_⟩
  rintro n' ⟨⟨s', hs'⟩, _⟩
  have hds' : delta F s' = delta (wythoffRow n') 0 := by
    unfold delta
    have e0 : (0 : ℤ) + s' = s' := zero_add s'
    have e1 : (1 : ℤ) + s' = s' + 1 := add_comm 1 s'
    have h0 := hs' 0
    have h1 := hs' 1
    rw [e0] at h0
    rw [e1] at h1
    rw [h0, h1, zero_add]
  have hs'_int : goldenRatio⁻¹ < delta F s' ∧ delta F s' < goldenRatio := by
    rw [hds']; exact wythoffRow_delta_in_interval n'
  have hsk : s' = k := delta_in_interval_unique hF hs'_int ⟨hk1, hk2⟩
  have h0 := hs' 0
  rw [zero_add, hsk] at h0
  change F k = (n' : ℤ) at h0
  omega

private theorem F3_isFibSeq {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (j : ℤ) :
    IsFibSeq (fun i => F1 i * F2 (j + 1) - F1 (i + 1) * F2 j) := by
  intro i
  dsimp only
  have h1 := hF1 i
  have h2 := hF1 (i + 1)
  have e1 : i + 1 + 2 = i + 2 + 1 := by ring
  have e2 : i + 1 + 1 = i + 2 := by ring
  rw [e1, e2] at h2
  rw [e2, h2, h1]
  ring

private theorem F3_char {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j : ℤ) :
    fibChar (fun i => F1 i * F2 (j + 1) - F1 (i + 1) * F2 j) = fibChar F1 * fibChar F2 := by
  have h10 := hF1 0
  have h11 := hF1 1
  have h2j := hF2 j
  have e1 : (1 : ℤ) + 2 = 3 := by ring
  have e2 : (1 : ℤ) + 1 = 2 := by ring
  have e3 : (0 : ℤ) + 2 = 2 := by ring
  have e4 : (0 : ℤ) + 1 = 1 := by ring
  rw [e1, e2] at h11
  rw [e3, e4] at h10
  have hid :
      (F1 1 * F2 (j + 1) - F1 2 * F2 j) ^ 2 -
        (F1 0 * F2 (j + 1) - F1 1 * F2 j) * (F1 2 * F2 (j + 1) - F1 3 * F2 j) =
      (F1 1 ^ 2 - F1 0 * F1 2) * (F2 (j + 1) ^ 2 - F2 j * F2 (j + 2)) := by
    rw [h11, h10, h2j]
    ring
  have hshift := fibChar_shift hF2 j
  unfold fibChar at hshift ⊢
  dsimp only at hshift ⊢
  simp only [show (1 : ℤ) + 1 = 2 by rfl, show (2 : ℤ) + 1 = 3 by rfl,
    show (0 : ℤ) + 1 = 1 by rfl]
  rw [hid, Int.natAbs_mul]
  congr 1
  have e5 : (1 : ℤ) + j = j + 1 := by ring
  have e6 : (0 : ℤ) + j = j := by ring
  have e7 : (2 : ℤ) + j = j + 2 := by ring
  rw [e5, e6, e7] at hshift
  exact hshift

private theorem F3_step_j {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j i : ℤ) :
    F1 i * F2 (j + 1 + 1) - F1 (i + 1) * F2 (j + 1) =
      -(F1 (i - 1) * F2 (j + 1) - F1 i * F2 j) := by
  have h2 := hF2 j
  have h1 := hF1 (i - 1)
  have e1 : i - 1 + 2 = i + 1 := by ring
  have e2 : i - 1 + 1 = i := by ring
  have e3 : j + 1 + 1 = j + 2 := by ring
  rw [e1, e2] at h1
  rw [e3, h2, h1]
  ring

private theorem F3_shift_j {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j0 d : ℤ) :
    ∀ i : ℤ, F1 i * F2 (j0 + d + 1) - F1 (i + 1) * F2 (j0 + d) =
      (-1 : ℤ) ^ d.natAbs * (F1 (i - d) * F2 (j0 + 1) - F1 (i - d + 1) * F2 j0) := by
  have hstep_pos : ∀ k : ℕ, ∀ i : ℤ,
      F1 i * F2 (j0 + k + 1) - F1 (i + 1) * F2 (j0 + k) =
      (-1 : ℤ) ^ k * (F1 (i - k) * F2 (j0 + 1) - F1 (i - k + 1) * F2 j0) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
        intro i
        have e1 : j0 + ((k + 1 : ℕ) : ℤ) = (j0 + k) + 1 := by push_cast; ring
        have hih := ih (i - 1)
        have e0 : i - 1 + 1 = i := by ring
        rw [e0] at hih
        rw [e1, F3_step_j hF1 hF2 (j0 + k) i, hih]
        have e2 : i - 1 - (k : ℤ) = i - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e2, pow_succ]
        ring
  have hstep_neg : ∀ k : ℕ, ∀ i : ℤ,
      F1 i * F2 (j0 - k + 1) - F1 (i + 1) * F2 (j0 - k) =
      (-1 : ℤ) ^ k * (F1 (i + k) * F2 (j0 + 1) - F1 (i + k + 1) * F2 j0) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
        intro i
        have h := F3_step_j hF1 hF2 (j0 - ((k + 1 : ℕ) : ℤ)) (i + 1)
        have e1 : j0 - ((k + 1 : ℕ) : ℤ) + 1 = j0 - (k : ℤ) := by push_cast; ring
        have e2 : i + 1 - 1 = i := by ring
        rw [e1, e2] at h
        have hih := ih (i + 1)
        have e3 : i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e3] at hih
        rw [e1, pow_succ]
        linarith
  cases d with
  | ofNat k =>
      intro i
      simpa using hstep_pos k i
  | negSucc k =>
      intro i
      have e : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      have hna : (Int.negSucc k).natAbs = k + 1 := rfl
      rw [hna, e]
      have e1 : j0 + -((k + 1 : ℕ) : ℤ) = j0 - ((k + 1 : ℕ) : ℤ) := by ring
      have e2 : i - -((k + 1 : ℕ) : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by ring
      rw [e1, e2]
      exact hstep_neg (k + 1) i

private theorem eventuallyPos_of_alpha_pos {F : ℤ → ℤ} (hF : IsFibSeq F) (ha : 0 < alpha F) :
    EventuallyPos F := by
  have hr : 1 < goldenRatio := Real.one_lt_goldenRatio
  obtain ⟨N, hN⟩ := pow_gt_of_one_lt hr (|beta F| / alpha F)
  refine ⟨(N : ℤ), ?_⟩
  intro i hi
  have hin : 0 ≤ i := le_trans (Nat.cast_nonneg N) hi
  have h1 : goldenRatio ^ (N : ℤ) ≤ goldenRatio ^ i := zpow_le_zpow_right₀ (le_of_lt hr) hi
  have h2 : |beta F| / alpha F < goldenRatio ^ i := lt_of_lt_of_le (by exact_mod_cast hN) h1
  have h3 : |beta F| < alpha F * goldenRatio ^ i := by
    have := (div_lt_iff₀ ha).mp h2
    linarith
  have hpsi_le : |goldenConj ^ i| ≤ 1 := by
    rw [abs_zpow_real]
    have ha_psi : |goldenConj| ≤ 1 := by
      rw [abs_of_neg Real.goldenConj_neg]
      linarith [Real.neg_one_lt_goldenConj]
    have hnonneg : 0 ≤ |goldenConj| := abs_nonneg goldenConj
    lift i to ℕ using hin
    rw [zpow_natCast]
    exact pow_le_one₀ hnonneg ha_psi
  have h4 : |beta F * goldenConj ^ i| ≤ |beta F| := by
    rw [abs_mul]
    calc |beta F| * |goldenConj ^ i| ≤ |beta F| * 1 :=
          mul_le_mul_of_nonneg_left hpsi_le (abs_nonneg _)
      _ = |beta F| := mul_one _
  have h5 : -(beta F * goldenConj ^ i) ≤ |beta F| := le_trans (neg_le_abs _) h4
  have hreal : (0 : ℝ) < (F i : ℝ) := by
    rw [binet hF i]
    linarith
  exact_mod_cast hreal

private theorem alpha_F3 {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (j : ℤ) :
    alpha (fun i => F1 i * F2 (j + 1) - F1 (i + 1) * F2 j) = alpha F1 * delta F2 j := by
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold alpha delta
  dsimp only
  simp only [show (1 : ℤ) + 1 = 2 by rfl, show (0 : ℤ) + 1 = 1 by rfl, Int.cast_sub, Int.cast_mul]
  have h12 : (F1 2 : ℝ) = (F1 1 : ℝ) + (F1 0 : ℝ) := by exact_mod_cast hF1 0
  rw [h12]
  unfold Real.goldenRatio Real.goldenConj
  field_simp [hs5]
  ring_nf
  rw [h5]
  ring

private theorem wythoffRow_eventuallyPos (n : ℕ) : EventuallyPos (wythoffRow n) := by
  have h0 : 0 ≤ wythoffRow n 0 := by
    change (0 : ℤ) ≤ (n : ℤ); positivity
  have h1 : 0 < wythoffRow n 1 := by
    change (0 : ℤ) < ⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋
    have hlt : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * goldenRatio := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hphi := Real.one_lt_goldenRatio
      nlinarith
    have : (1 : ℤ) ≤ ⌊((n + 1 : ℕ) : ℝ) * goldenRatio⌋ := Int.le_floor.mpr (by exact_mod_cast hlt)
    omega
  have hge : ∀ k : ℕ, 0 ≤ wythoffRow n (k : ℤ) ∧ 0 < wythoffRow n ((k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ k ih =>
        refine ⟨le_of_lt (by simpa [Nat.cast_succ] using ih.2), ?_⟩
        have hrec := wythoffRow_isFibSeq n (k : ℤ)
        have e : ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 := by push_cast; ring
        rw [e, hrec]
        omega
  refine ⟨1, ?_⟩
  intro i hi
  lift i - 1 to ℕ using (by omega) with k hk
  have : i = (k : ℤ) + 1 := by omega
  rw [this]
  exact (hge k).2

end A022344Proof

open OMA.S_oeis_a022344 A022344Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a022344.main := by
  refine ⟨fun F hF hpos => exists_unique_row hF hpos, ?_⟩
  intro F1 F2 hF1 hpos1 hF2 hpos2 n m hn hm
  obtain ⟨j0, hj0_lo, _⟩ := exists_delta_in_interval hF2 hpos2
  have hj0_pos : 0 < delta F2 j0 := lt_trans (inv_pos.mpr Real.goldenRatio_pos) hj0_lo
  let F30 : ℤ → ℤ := fun i => F1 i * F2 (j0 + 1) - F1 (i + 1) * F2 j0
  have hF30_fib : IsFibSeq F30 := F3_isFibSeq hF1 j0
  have hF30_pos : EventuallyPos F30 := by
    apply eventuallyPos_of_alpha_pos hF30_fib
    rw [alpha_F3 hF1 j0]
    exact mul_pos (alpha_pos hF1 hpos1) hj0_pos
  obtain ⟨p, ⟨hp_app, hp_char⟩, hp_uniq⟩ := exists_unique_row hF30_fib hF30_pos
  have hchar1 : fibChar F1 = a022344 n := by
    obtain ⟨s, hs⟩ := hn
    rw [← fibChar_shift hF1 s, show (fun i => F1 (i + s)) = wythoffRow n from funext hs,
      fibChar_wythoff n]
  have hchar2 : fibChar F2 = a022344 m := by
    obtain ⟨s, hs⟩ := hm
    rw [← fibChar_shift hF2 s, show (fun i => F2 (i + s)) = wythoffRow m from funext hs,
      fibChar_wythoff m]
  have hp_mul : a022344 p = a022344 n * a022344 m := by
    rw [← hp_char, F3_char hF1 hF2 j0, hchar1, hchar2]
  refine ⟨p, ⟨hp_mul, ⟨j0, hF30_fib, hF30_pos, hp_app, hp_char⟩, ?_⟩, ?_⟩
  · intro j
    refine ⟨F3_isFibSeq hF1 j, ?_, ?_⟩
    · rw [F3_char hF1 hF2 j, hchar1, hchar2, hp_mul]
    · have hsh := F3_shift_j hF1 hF2 j0 (j - j0)
      have hj_eq : j0 + (j - j0) = j := by ring
      rw [hj_eq] at hsh
      obtain ⟨s, hs⟩ := hp_app
      rcases Nat.even_or_odd (j - j0).natAbs with ⟨r, hr⟩ | ⟨r, hr⟩
      · left
        refine ⟨s + (j - j0), ?_⟩
        intro i
        dsimp only
        rw [hsh (i + (s + (j - j0)))]
        have hpow : (-1 : ℤ) ^ (j - j0).natAbs = 1 := by
          rw [hr, show r + r = 2 * r by omega, pow_mul]; norm_num
        rw [hpow, one_mul]
        have e1 : i + (s + (j - j0)) - (j - j0) = i + s := by ring
        rw [e1]
        exact hs i
      · right
        refine ⟨s + (j - j0), ?_⟩
        intro i
        dsimp only
        rw [hsh (i + (s + (j - j0)))]
        have hpow : (-1 : ℤ) ^ (j - j0).natAbs = -1 := by
          rw [hr, pow_succ, pow_mul]; norm_num
        rw [hpow]
        have e1 : i + (s + (j - j0)) - (j - j0) = i + s := by ring
        rw [e1]
        simpa using hs i
  · rintro p' ⟨_, _, hall⟩
    have h0 := (hall j0).2.2
    rcases h0 with hp'_pos | hp'_neg
    · exact hp_uniq p' ⟨hp'_pos, by
        obtain ⟨s, hs⟩ := hp'_pos
        rw [← fibChar_shift hF30_fib s,
          show (fun i => F30 (i + s)) = wythoffRow p' from funext hs,
          fibChar_wythoff p']⟩
    · exfalso
      obtain ⟨s, hs⟩ := hp'_neg
      obtain ⟨I1, hI1⟩ := hF30_pos
      obtain ⟨I2, hI2⟩ := wythoffRow_eventuallyPos p'
      let m0 := max I1 (I2 + s)
      have hpos1' : 0 < F30 m0 := hI1 m0 (le_max_left _ _)
      have hpos2' : 0 < wythoffRow p' (m0 - s) := hI2 (m0 - s) (by omega)
      have hEq := hs (m0 - s)
      have e : m0 - s + s = m0 := by ring
      rw [e] at hEq
      dsimp only at hEq
      linarith
