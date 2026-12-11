import OMAStatements.S_mo_303773

open OMA.S_mo_303773
open scoped BigOperators

namespace OMA.P_mo_303773

-- ============================================================================
-- Section 1: Part 1 — Finite Energy & Uniform Gershgorin Spectral Bound
-- ============================================================================

private lemma card_band_filter_le {n : ℕ} (k : ℕ) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n => ¬(i.val + k < j.val ∨ j.val + k < i.val))).card ≤
      2 * k + 1 := by
  have hcard :
      (Finset.univ.filter (fun j : Fin n => ¬(i.val + k < j.val ∨ j.val + k < i.val))).card ≤
      (Finset.Icc (i.val - k) (i.val + k)).card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin n => j.val) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
      omega
    · intro a _ b _ hab
      exact Fin.ext hab
  have hicc : (Finset.Icc (i.val - k) (i.val + k)).card ≤ 2 * k + 1 := by
    rw [Nat.card_Icc]
    omega
  exact hcard.trans hicc

private lemma row_sum_sq_le {n : ℕ} (k : ℕ) (A : Fin n → Fin n → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hBand : IsBandMatrix k A) (hBound : ∀ i j : Fin n, ‖A i j‖ ≤ M) (i : Fin n) :
    ∑ j : Fin n, ‖A i j‖ ^ 2 ≤ (2 * (k : ℝ) + 1) * M ^ 2 := by
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => ¬(i.val + k < j.val ∨ j.val + k < i.val))
  have hsplit : ∑ j : Fin n, ‖A i j‖ ^ 2 = ∑ j ∈ S, ‖A i j‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n => ¬(i.val + k < j.val ∨ j.val + k < i.val)) (fun j => ‖A i j‖ ^ 2)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬¬(i.val + k < j.val ∨ j.val + k < i.val)),
          ‖A i j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      rw [hBand i j hj, norm_zero, sq, mul_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  calc
    ∑ j ∈ S, ‖A i j‖ ^ 2 ≤ ∑ _j ∈ S, M ^ 2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      nlinarith [norm_nonneg (A i j), hBound i j]
    _ = (S.card : ℝ) * M ^ 2 := by simp
    _ ≤ (2 * (k : ℝ) + 1) * M ^ 2 := by
      have hcard : (S.card : ℝ) ≤ 2 * (k : ℝ) + 1 := by
        exact_mod_cast card_band_filter_le k i
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg M)

private lemma row_sum_norm_le {n : ℕ} (k : ℕ) (A : Fin n → Fin n → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hBand : IsBandMatrix k A) (hBound : ∀ i j : Fin n, ‖A i j‖ ≤ M) (i : Fin n) :
    ∑ j : Fin n, ‖A i j‖ ≤ (2 * (k : ℝ) + 1) * M := by
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => ¬(i.val + k < j.val ∨ j.val + k < i.val))
  have hsplit : ∑ j : Fin n, ‖A i j‖ = ∑ j ∈ S, ‖A i j‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n => ¬(i.val + k < j.val ∨ j.val + k < i.val)) (fun j => ‖A i j‖)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬¬(i.val + k < j.val ∨ j.val + k < i.val)),
          ‖A i j‖ = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      rw [hBand i j hj, norm_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  calc
    ∑ j ∈ S, ‖A i j‖ ≤ ∑ _j ∈ S, M := Finset.sum_le_sum (fun j _ => hBound i j)
    _ = (S.card : ℝ) * M := by simp
    _ ≤ (2 * (k : ℝ) + 1) * M := by
      have hcard : (S.card : ℝ) ≤ 2 * (k : ℝ) + 1 := by
        exact_mod_cast card_band_filter_le k i
      exact mul_le_mul_of_nonneg_right hcard hM

private theorem part1_energy_and_gershgorin {n : ℕ} (k : ℕ) (A : Fin n → Fin n → ℂ) (M : ℝ)
    (hn : 0 < n) (hM : 0 ≤ M) (hBand : IsBandMatrix k A) (hBound : ∀ i j : Fin n, ‖A i j‖ ≤ M) :
    normalizedFrobeniusEnergy A ≤ (2 * (k : ℝ) + 1) * M ^ 2 ∧
    (∀ lam : ℂ, IsEigenvalue A lam →
      (∃ i : Fin n,
        ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖) ∧
      ‖lam‖ ≤ (2 * (k : ℝ) + 1) * M) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have henergy : normalizedFrobeniusEnergy A ≤ (2 * (k : ℝ) + 1) * M ^ 2 := by
    unfold normalizedFrobeniusEnergy
    have hsum :
        ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 ≤ (n : ℝ) * ((2 * (k : ℝ) + 1) * M ^ 2) := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2
            ≤ ∑ _i : Fin n, (2 * (k : ℝ) + 1) * M ^ 2 :=
          Finset.sum_le_sum (fun i _ => row_sum_sq_le k A M hM hBand hBound i)
        _ = (n : ℝ) * ((2 * (k : ℝ) + 1) * M ^ 2) := by simp
    calc
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((2 * (k : ℝ) + 1) * M ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 * (k : ℝ) + 1) * M ^ 2 := by field_simp [hnR.ne']
  refine ⟨henergy, ?_⟩
  intro lam ⟨v, ⟨i₀, hv₀⟩, hAv⟩
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin n => ‖v j‖) ⟨i₀, Finset.mem_univ i₀⟩
  have hvi_pos : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hv₀) (hmax i₀ (Finset.mem_univ i₀))
  have hrow : ∑ j : Fin n, A i j * v j = lam * v i := congr_fun hAv i
  have hsplit :
      ∑ j : Fin n, A i j * v j =
        A i i * v i + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), A i j * v j := by
    have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n => j = i) (fun j => A i j * v j)).symm
    simpa [Finset.filter_eq'] using h
  have hdiff :
      (lam - A i i) * v i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), A i j * v j := by
    rw [sub_mul, ← hrow, hsplit]
    ring
  have hgersh_mul :
      ‖lam - A i i‖ * ‖v i‖ ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖) * ‖v i‖ := by
    calc
      ‖lam - A i i‖ * ‖v i‖ = ‖(lam - A i i) * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), A i j * v j‖ := by rw [hdiff]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j * v j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖ * ‖v i‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖) * ‖v i‖ :=
        (Finset.sum_mul _ _ _).symm
  have hgersh : ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖ :=
    le_of_mul_le_mul_right hgersh_mul hvi_pos
  have hnorm_split :
      ‖A i i‖ + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖ =
        ∑ j : Fin n, ‖A i j‖ := by
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n => j = i) (fun j => ‖A i j‖)
    simpa [Finset.filter_eq'] using h
  have hlam : ‖lam‖ ≤ (2 * (k : ℝ) + 1) * M := by
    have htri : ‖lam‖ ≤ ‖lam - A i i‖ + ‖A i i‖ := by
      have h := norm_add_le (lam - A i i) (A i i)
      simpa using h
    calc
      ‖lam‖ ≤ ‖lam - A i i‖ + ‖A i i‖ := htri
      _ ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖) + ‖A i i‖ := by
        linarith
      _ = ∑ j : Fin n, ‖A i j‖ := by linarith
      _ ≤ (2 * (k : ℝ) + 1) * M := row_sum_norm_le k A M hM hBand hBound i
  exact ⟨⟨i, hgersh⟩, hlam⟩

-- ============================================================================
-- Section 2: Part 2 — Diagonal Case (k = 0) Spectrum & L^2 Convergence
-- ============================================================================

private theorem part2_diag_spectrum {n : ℕ} (d : Fin n → ℂ) :
    IsBandMatrix 0 (diagMat d) ∧
    (∀ lam : ℂ, IsEigenvalue (diagMat d) lam ↔ ∃ i : Fin n, lam = d i) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    unfold diagMat
    have hne : i ≠ j := by
      intro h
      subst h
      omega
    simp [hne]
  · intro lam
    constructor
    · rintro ⟨v, ⟨i, hvi⟩, hAv⟩
      have hi : (∑ j : Fin n, diagMat d i j * v j) = lam * v i := congr_fun hAv i
      have hsum : (∑ j : Fin n, diagMat d i j * v j) = d i * v i := by
        unfold diagMat
        simp
      rw [hsum] at hi
      exact ⟨i, mul_right_cancel₀ hvi hi.symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, ⟨i, by simp⟩, ?_⟩
      funext r
      unfold matMulVec diagMat
      by_cases hri : r = i
      · subst hri
        simp
      · simp [hri]

private theorem part3_diag_l2_convergence {n m : ℕ} (w : Fin m → ℝ) (X : Fin m → Fin n → ℂ)
    (phi : ℂ → ℝ) (mu sigmaSq : ℝ) (hn : 0 < n) (_hsigma : 0 ≤ sigmaSq)
    (_hw_nonneg : ∀ om : Fin m, 0 ≤ w om) (_hw_sum : ∑ om : Fin m, w om = 1)
    (_hmean : ∀ i : Fin n, ∑ om : Fin m, w om * phi (X om i) = mu)
    (hvar : ∀ i : Fin n, ∑ om : Fin m, w om * (phi (X om i) - mu) ^ 2 ≤ sigmaSq)
    (huncorr : ∀ i j : Fin n, i ≠ j →
      ∑ om : Fin m, w om * (phi (X om i) - mu) * (phi (X om j) - mu) = 0) :
    ∑ om : Fin m, w om * (empiricalMean (X om) phi - mu) ^ 2 ≤ sigmaSq / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrewrite : ∀ om : Fin m,
      empiricalMean (X om) phi - mu =
        (1 / (n : ℝ)) * ∑ i : Fin n, (phi (X om i) - mu) := by
    intro om
    unfold empiricalMean
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR.ne']
  have hexpand :
      ∑ om : Fin m, w om * (empiricalMean (X om) phi - mu) ^ 2 =
        (1 / (n : ℝ)) ^ 2 *
          ∑ i : Fin n, ∑ j : Fin n,
            ∑ om : Fin m, w om * (phi (X om i) - mu) * (phi (X om j) - mu) := by
    have hstep1 :
        ∑ om : Fin m, w om * (empiricalMean (X om) phi - mu) ^ 2 =
          (1 / (n : ℝ)) ^ 2 *
            ∑ om : Fin m, ∑ i : Fin n, ∑ j : Fin n,
              w om * (phi (X om i) - mu) * (phi (X om j) - mu) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun om _ => ?_)
      rw [hrewrite om, mul_pow]
      have hsq :
          (∑ i : Fin n, (phi (X om i) - mu)) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n, (phi (X om i) - mu) * (phi (X om j) - mu) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
      rw [hsq]
      calc
        w om * ((1 / (n : ℝ)) ^ 2 *
            ∑ i : Fin n, ∑ j : Fin n, (phi (X om i) - mu) * (phi (X om j) - mu))
            = (1 / (n : ℝ)) ^ 2 *
                (w om * ∑ i : Fin n, ∑ j : Fin n, (phi (X om i) - mu) * (phi (X om j) - mu)) := by
          ring
        _ = (1 / (n : ℝ)) ^ 2 *
              ∑ i : Fin n, ∑ j : Fin n,
                w om * (phi (X om i) - mu) * (phi (X om j) - mu) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hstep1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
  rw [hexpand]
  have hdiag :
      ∑ i : Fin n, ∑ j : Fin n,
        ∑ om : Fin m, w om * (phi (X om i) - mu) * (phi (X om j) - mu) =
      ∑ i : Fin n, ∑ om : Fin m, w om * (phi (X om i) - mu) ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun om _ => by ring)
    · intro j _ hji
      exact huncorr i j hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdiag]
  have hsum_le :
      ∑ i : Fin n, ∑ om : Fin m, w om * (phi (X om i) - mu) ^ 2 ≤ (n : ℝ) * sigmaSq := by
    calc
      ∑ i : Fin n, ∑ om : Fin m, w om * (phi (X om i) - mu) ^ 2
          ≤ ∑ _i : Fin n, sigmaSq := Finset.sum_le_sum (fun i _ => hvar i)
      _ = (n : ℝ) * sigmaSq := by simp
  calc
    (1 / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∑ om : Fin m, w om * (phi (X om i) - mu) ^ 2
        ≤ (1 / (n : ℝ)) ^ 2 * ((n : ℝ) * sigmaSq) :=
      mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = sigmaSq / (n : ℝ) := by field_simp [hnR.ne']

-- ============================================================================
-- Section 3: Part 4 — Non-Hermitian Tridiagonal Toeplitz Spectrum & Arcsine Law
-- ============================================================================

private lemma sin_shift_sum (k : ℕ) (theta : ℝ) :
    Real.sin ((k : ℝ) * theta) + Real.sin (((k + 2 : ℕ) : ℝ) * theta) =
      2 * Real.sin (((k + 1 : ℕ) : ℝ) * theta) * Real.cos theta := by
  have h1 : (k : ℝ) * theta = ((k + 1 : ℕ) : ℝ) * theta - theta := by push_cast; ring
  have h2 : ((k + 2 : ℕ) : ℝ) * theta = ((k + 1 : ℕ) : ℝ) * theta + theta := by push_cast; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

private lemma tridiag_eigenval_isEigenvalue (n : ℕ) (a b c : ℝ)
    (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) (m : Fin n) :
    IsEigenvalue (tridiagToeplitz n a b c) (tridiagEigenval n a b c m) := by
  let theta : ℝ := ((m.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)
  let r : ℝ := Real.sqrt (c / b)
  let s : ℝ := Real.sqrt (b * c)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hc hb)
  have hbr : b * r = s := by
    have h1 : b * Real.sqrt (c / b) = Real.sqrt (b ^ 2 * (c / b)) := by
      rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    have h2 : b ^ 2 * (c / b) = b * c := by field_simp [hb.ne']
    rw [h1, h2]
  have hcr : c = s * r := by
    have h1 : Real.sqrt (b * c) * Real.sqrt (c / b) = Real.sqrt ((b * c) * (c / b)) := by
      rw [← Real.sqrt_mul (mul_nonneg hb.le hc.le)]
    have h2 : (b * c) * (c / b) = c ^ 2 := by field_simp [hb.ne']
    rw [h1, h2, Real.sqrt_sq hc.le]
  let v : Fin n → ℂ := fun j => ((r ^ j.val * Real.sin (((j.val + 1 : ℕ) : ℝ) * theta) : ℝ) : ℂ)
  refine ⟨v, ?_, ?_⟩
  · refine ⟨⟨0, hn⟩, ?_⟩
    have htheta_pos : 0 < theta := by positivity
    have htheta_lt : theta < Real.pi := by
      have hm_lt : (m.val + 1 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ m.isLt
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      rw [div_lt_iff₀ hn1_pos]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin theta := Real.sin_pos_of_pos_of_lt_pi htheta_pos htheta_lt
    simp only [v, pow_zero, zero_add, Nat.cast_one, one_mul]
    exact Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  · funext i
    unfold matMulVec tridiagToeplitz tridiagEigenval
    have hreal_eq :
        (∑ j : Fin n,
          (if i.val = j.val then (a : ℂ)
           else if i.val + 1 = j.val then (b : ℂ)
           else if j.val + 1 = i.val then (c : ℂ)
           else 0) * v j) =
        (((a + 2 * s * Real.cos theta) *
          (r ^ i.val * Real.sin (((i.val + 1 : ℕ) : ℝ) * theta)) : ℝ) : ℂ) := by
      have hterm_zero : ∀ j : Fin n,
          j.val ≠ i.val → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val →
          (if i.val = j.val then (a : ℂ)
           else if i.val + 1 = j.val then (b : ℂ)
           else if j.val + 1 = i.val then (c : ℂ)
           else 0) * v j = 0 := by
        intro j h1 h2 h3
        have h1' : ¬(i.val = j.val) := fun h => h1 h.symm
        simp [h1', h2, h3]
      have hdiag_term :
          (if i.val = i.val then (a : ℂ)
           else if i.val + 1 = i.val then (b : ℂ)
           else if i.val + 1 = i.val then (c : ℂ)
           else 0) * v i =
          ((a * (r ^ i.val * Real.sin (((i.val + 1 : ℕ) : ℝ) * theta)) : ℝ) : ℂ) := by
        simp [v]
      have hupper :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val + 1 = j.val),
            (if i.val = j.val then (a : ℂ)
             else if i.val + 1 = j.val then (b : ℂ)
             else if j.val + 1 = i.val then (c : ℂ)
             else 0) * v j) =
          ((s * r ^ i.val * Real.sin (((i.val + 2 : ℕ) : ℝ) * theta) : ℝ) : ℂ) := by
        by_cases hi : i.val + 1 < n
        · let j₁ : Fin n := ⟨i.val + 1, hi⟩
          have hfilt : Finset.univ.filter (fun j : Fin n => i.val + 1 = j.val) = {j₁} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext h.symm, fun h => by subst h; rfl⟩
          rw [hfilt, Finset.sum_singleton]
          have hne : ¬(i.val = j₁.val) := by simp [j₁]
          have heq : i.val + 1 = j₁.val := rfl
          simp only [hne, heq, ↓reduceIte, v]
          dsimp only [j₁]
          rw [← Complex.ofReal_mul]
          congr 1
          rw [pow_succ]
          have hmul : b * (r ^ i.val * r) = s * r ^ i.val := by
            calc
              b * (r ^ i.val * r) = (b * r) * r ^ i.val := by ring
              _ = s * r ^ i.val := by rw [hbr]
          calc
            b * (r ^ i.val * r * Real.sin (((i.val + 1 + 1 : ℕ) : ℝ) * theta))
                = (b * (r ^ i.val * r)) * Real.sin (((i.val + 2 : ℕ) : ℝ) * theta) := by ring
            _ = s * r ^ i.val * Real.sin (((i.val + 2 : ℕ) : ℝ) * theta) := by rw [hmul]
        · have hfilt : Finset.univ.filter (fun j : Fin n => i.val + 1 = j.val) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hfilt, Finset.sum_empty]
          have hi_eq : i.val + 1 = n := by omega
          have harg : (((i.val + 2 : ℕ) : ℝ) * theta) = ((m.val + 1 : ℕ) : ℝ) * Real.pi := by
            have h1 : ((i.val + 2 : ℕ) : ℝ) = (n + 1 : ℝ) := by
              exact_mod_cast show i.val + 2 = n + 1 by omega
            have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
            simp only [theta, h1]
            push_cast
            field_simp [hn1_ne]
          rw [harg, Real.sin_nat_mul_pi]
          simp
      have hlower :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 = i.val),
            (if i.val = j.val then (a : ℂ)
             else if i.val + 1 = j.val then (b : ℂ)
             else if j.val + 1 = i.val then (c : ℂ)
             else 0) * v j) =
          ((s * r ^ i.val * Real.sin ((i.val : ℝ) * theta) : ℝ) : ℂ) := by
        by_cases hi : 0 < i.val
        · let j₀ : Fin n := ⟨i.val - 1, by omega⟩
          have hfilt : Finset.univ.filter (fun j : Fin n => j.val + 1 = i.val) = {j₀} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext (by simp [j₀]; omega), fun h => by subst h; simp [j₀]; omega⟩
          rw [hfilt, Finset.sum_singleton]
          have hne1 : ¬(i.val = j₀.val) := by simp [j₀]; omega
          have hne2 : ¬(i.val + 1 = j₀.val) := by simp [j₀]; omega
          have heq : j₀.val + 1 = i.val := by simp [j₀]; omega
          simp only [hne1, hne2, heq, ↓reduceIte, v, j₀]
          have hpow : c * r ^ (i.val - 1) = s * r ^ i.val := by
            have hidx : i.val = (i.val - 1) + 1 := by omega
            conv_rhs => rw [hidx, pow_succ]
            calc
              c * r ^ (i.val - 1) = (s * r) * r ^ (i.val - 1) := by rw [hcr]
              _ = s * (r ^ (i.val - 1) * r) := by ring
          rw [← Complex.ofReal_mul]
          congr 1
          calc
            c * (r ^ (i.val - 1) * Real.sin ((i.val : ℝ) * theta))
                = (c * r ^ (i.val - 1)) * Real.sin ((i.val : ℝ) * theta) := by ring
            _ = s * r ^ i.val * Real.sin ((i.val : ℝ) * theta) := by rw [hpow]
        · have hfilt : Finset.univ.filter (fun j : Fin n => j.val + 1 = i.val) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hfilt, Finset.sum_empty]
          have hi0 : i.val = 0 := by omega
          simp [hi0]
      let f : Fin n → ℂ := fun j =>
        (if i.val = j.val then (a : ℂ)
         else if i.val + 1 = j.val then (b : ℂ)
         else if j.val + 1 = i.val then (c : ℂ)
         else 0) * v j
      have hdecomp :
          ∑ j : Fin n, f j =
            f i +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val + 1 = j.val), f j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 = i.val), f j) := by
        let S0 : Finset (Fin n) := {i}
        let S1 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => i.val + 1 = j.val)
        let S2 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val + 1 = i.val)
        have hd01 : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro j hj0 hj1
          simp only [S0, S1, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj0 hj1
          subst hj0
          omega
        have hd02 : Disjoint S0 S2 := by
          rw [Finset.disjoint_left]
          intro j hj0 hj2
          simp only [S0, S2, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj0 hj2
          subst hj0
          omega
        have hd12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          omega
        have hsub : ∑ j : Fin n, f j = ∑ j ∈ S0 ∪ S1 ∪ S2, f j := by
          refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
          simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, not_or] at hj
          exact hterm_zero j (fun h => hj.1.1 (Fin.ext h)) hj.1.2 hj.2
        rw [hsub, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.sum_union hd01, Finset.sum_singleton]
      rw [hdecomp]; dsimp only [f]; rw [hdiag_term, hupper, hlower]
      norm_cast
      have hsin := sin_shift_sum i.val theta
      calc
        a * (r ^ i.val * Real.sin (((i.val + 1 : ℕ) : ℝ) * theta)) +
            s * r ^ i.val * Real.sin (((i.val + 2 : ℕ) : ℝ) * theta) +
            s * r ^ i.val * Real.sin ((i.val : ℝ) * theta)
            = a * (r ^ i.val * Real.sin (((i.val + 1 : ℕ) : ℝ) * theta)) +
                s * r ^ i.val *
                  (Real.sin ((i.val : ℝ) * theta) + Real.sin (((i.val + 2 : ℕ) : ℝ) * theta)) := by
          ring
        _ = a * (r ^ i.val * Real.sin (((i.val + 1 : ℕ) : ℝ) * theta)) +
              s * r ^ i.val * (2 * Real.sin (((i.val + 1 : ℕ) : ℝ) * theta) * Real.cos theta) := by
          rw [hsin]
        _ = (a + 2 * s * Real.cos theta) *
              (r ^ i.val * Real.sin (((i.val + 1 : ℕ) : ℝ) * theta)) := by
          ring
    rw [hreal_eq]
    simp only [v, s, theta]
    push_cast
    ring

private lemma tridiag_eigenval_injective (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Function.Injective (tridiagEigenval n a b c) := by
  intro m₁ m₂ h
  have hR :
      a + 2 * Real.sqrt (b * c) * Real.cos (((m₁.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) =
      a + 2 * Real.sqrt (b * c) * Real.cos (((m₂.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) :=
    Complex.ofReal_injective h
  have hs_pos : 0 < 2 * Real.sqrt (b * c) := by
    have := Real.sqrt_pos.mpr (mul_pos hb hc)
    linarith
  have hcos :
      Real.cos (((m₁.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) =
      Real.cos (((m₂.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) :=
    mul_left_cancel₀ hs_pos.ne' (add_left_cancel hR)
  have hmem : ∀ m : Fin n,
      ((m.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro m
    refine ⟨by positivity, ?_⟩
    have hm_le : (m.val + 1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ m.isLt.le
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [div_le_iff₀ hn1_pos]
    nlinarith [Real.pi_pos]
  have harg :
      ((m₁.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) =
      ((m₂.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ) :=
    Real.strictAntiOn_cos.injOn (hmem m₁) (hmem m₂) hcos
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmul : (m₁.val + 1 : ℝ) * Real.pi = (m₂.val + 1 : ℝ) * Real.pi := by
    rwa [div_left_inj' hn1_ne] at harg
  have hvalR : (m₁.val : ℝ) = (m₂.val : ℝ) := by
    have := mul_right_cancel₀ Real.pi_ne_zero hmul
    linarith
  exact Fin.ext (Nat.cast_injective hvalR)

private lemma integral_partition (f : ℝ → ℝ) (hf : Continuous f) (n : ℕ) (hn : 0 < n) :
    ∫ theta in (0 : ℝ)..Real.pi, f theta =
      ∑ m : Fin n,
        ∫ theta in ((m.val : ℝ) * Real.pi / (n : ℝ))..(((m.val + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)),
          f theta := by
  have haux : ∀ k : ℕ,
      ∫ theta in (0 : ℝ)..((k : ℝ) * Real.pi / (n : ℝ)), f theta =
        ∑ m ∈ Finset.range k,
          ∫ theta in ((m : ℝ) * Real.pi / (n : ℝ))..(((m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)),
            f theta := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hpi : ((n : ℝ) * Real.pi / (n : ℝ)) = Real.pi := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hnR]
  conv_lhs => rw [← hpi]
  rw [haux n, Fin.sum_univ_eq_sum_range
    (fun m => ∫ theta in ((m : ℝ) * Real.pi / (n : ℝ))..(((m + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)),
      f theta)]

private lemma tridiag_arcsine_rate (n : ℕ) (a b c : ℝ) (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (phi : ℂ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ z w : ℂ, |phi z - phi w| ≤ L * ‖z - w‖) :
    |empiricalMean (tridiagEigenval n a b c) phi - arcsineIntegral a b c phi| ≤
      2 * Real.pi * L * Real.sqrt (b * c) / (n : ℝ) := by
  let s : ℝ := Real.sqrt (b * c)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  let f : ℝ → ℝ := fun theta => phi (((a + 2 * s * Real.cos theta : ℝ) : ℂ))
  have hf_lip : ∀ t₁ t₂ : ℝ, |f t₁ - f t₂| ≤ 2 * L * s * |t₁ - t₂| := by
    intro t₁ t₂
    have h1 := hLip (((a + 2 * s * Real.cos t₁ : ℝ) : ℂ)) (((a + 2 * s * Real.cos t₂ : ℝ) : ℂ))
    have hnorm :
        ‖(((a + 2 * s * Real.cos t₁ : ℝ) : ℂ)) - (((a + 2 * s * Real.cos t₂ : ℝ) : ℂ))‖ =
          2 * s * |Real.cos t₁ - Real.cos t₂| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsub :
          (a + 2 * s * Real.cos t₁) - (a + 2 * s * Real.cos t₂) =
            2 * s * (Real.cos t₁ - Real.cos t₂) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    have hcos : |Real.cos t₁ - Real.cos t₂| ≤ |t₁ - t₂| := by
      have hint : ∫ x in t₂..t₁, (-Real.sin x) = Real.cos t₁ - Real.cos t₂ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => Real.hasDerivAt_cos x)
          (Real.continuous_sin.neg.intervalIntegrable _ _)
      rw [← hint]
      have hbound : ∀ x ∈ Set.uIoc t₂ t₁, ‖-Real.sin x‖ ≤ (1 : ℝ) := by
        intro x _
        rw [norm_neg, Real.norm_eq_abs]
        exact Real.abs_sin_le_one x
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simpa [Real.norm_eq_abs] using hle
    calc
      |f t₁ - f t₂| ≤ L * (2 * s * |Real.cos t₁ - Real.cos t₂|) := by rwa [hnorm] at h1
      _ ≤ L * (2 * s * |t₁ - t₂|) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (by positivity)) hL
      _ = 2 * L * s * |t₁ - t₂| := by ring
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x eps heps
    refine ⟨eps / (2 * L * s + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hpos : 0 < 2 * L * s + 1 := by positivity
    calc
      |f y - f x| ≤ 2 * L * s * |y - x| := hf_lip y x
      _ ≤ (2 * L * s + 1) * |y - x| := by
        nlinarith [abs_nonneg (y - x)]
      _ < (2 * L * s + 1) * (eps / (2 * L * s + 1)) :=
        mul_lt_mul_of_pos_left hy hpos
      _ = eps := by field_simp [hpos.ne']
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  let x : ℕ → ℝ := fun k => (k : ℝ) * Real.pi / (n : ℝ)
  let th : Fin n → ℝ := fun m => ((m.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)
  have hmean_int :
      empiricalMean (tridiagEigenval n a b c) phi =
        (1 / Real.pi) * ∑ m : Fin n, ∫ _theta in x m.val..x (m.val + 1), f (th m) := by
    unfold empiricalMean tridiagEigenval
    have hstep : ∀ m : Fin n,
        ∫ _theta in x m.val..x (m.val + 1), f (th m) = (Real.pi / (n : ℝ)) * f (th m) := by
      intro m
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : x (m.val + 1) - x m.val = Real.pi / (n : ℝ) := by
        simp only [x]
        push_cast
        ring
      rw [hlen]
    simp_rw [hstep, ← Finset.mul_sum]
    have hf_eq : ∀ m : Fin n,
        phi (((a + 2 * Real.sqrt (b * c) *
          Real.cos (((m.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)) : ℝ) : ℂ)) = f (th m) := by
      intro m
      rfl
    simp_rw [hf_eq]
    field_simp [hpi.ne', hnR.ne']
  have harc_int :
      arcsineIntegral a b c phi =
        (1 / Real.pi) * ∑ m : Fin n, ∫ theta in x m.val..x (m.val + 1), f theta := by
    unfold arcsineIntegral
    rw [integral_partition f hf_cont n hn]
  rw [hmean_int, harc_int, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  have hsub_int : ∀ m : Fin n,
      (∫ _theta in x m.val..x (m.val + 1), f (th m)) -
      (∫ theta in x m.val..x (m.val + 1), f theta) =
        ∫ theta in x m.val..x (m.val + 1), (f (th m) - f theta) := by
    intro m
    exact (intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  simp_rw [hsub_int]
  have hpiece : ∀ m : Fin n,
      |∫ theta in x m.val..x (m.val + 1), (f (th m) - f theta)| ≤
        (2 * L * s * (Real.pi / (n : ℝ))) * (Real.pi / (n : ℝ)) := by
    intro m
    have hx_le : x m.val ≤ x (m.val + 1) := by
      have : (m.val : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m.val
      simp only [x]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hpi.le) hnR.le
    have hth_lo : x m.val ≤ th m := by
      simp only [x, th]
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      rw [div_le_div_iff₀ hnR hn1_pos]
      have hm_le : (m.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast m.isLt.le
      nlinarith [hpi]
    have hth_hi : th m ≤ x (m.val + 1) := by
      simp only [x, th]
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      rw [div_le_div_iff₀ hn1_pos hnR]
      push_cast
      nlinarith [hpi]
    have hbound : ∀ theta ∈ Set.uIoc (x m.val) (x (m.val + 1)),
        ‖f (th m) - f theta‖ ≤ 2 * L * s * (Real.pi / (n : ℝ)) := by
      intro theta htheta
      rw [Set.uIoc_of_le hx_le] at htheta
      rw [Real.norm_eq_abs]
      have hdist : |th m - theta| ≤ Real.pi / (n : ℝ) := by
        have hlen : x (m.val + 1) - x m.val = Real.pi / (n : ℝ) := by
          simp only [x]
          push_cast
          ring
        rw [abs_le]
        constructor <;> linarith [htheta.1, htheta.2]
      calc
        |f (th m) - f theta| ≤ 2 * L * s * |th m - theta| := hf_lip (th m) theta
        _ ≤ 2 * L * s * (Real.pi / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hnorm
    have hlen : |x (m.val + 1) - x m.val| = Real.pi / (n : ℝ) := by
      have h1 : x (m.val + 1) - x m.val = Real.pi / (n : ℝ) := by
        simp only [x]
        push_cast
        ring
      rw [h1, abs_of_nonneg (by positivity)]
    rwa [hlen] at hnorm
  calc
    (1 / Real.pi) * |∑ m : Fin n, ∫ theta in x m.val..x (m.val + 1), (f (th m) - f theta)|
        ≤ (1 / Real.pi) *
            ∑ m : Fin n, |∫ theta in x m.val..x (m.val + 1), (f (th m) - f theta)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / Real.pi) *
          ∑ _m : Fin n, (2 * L * s * (Real.pi / (n : ℝ))) * (Real.pi / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => hpiece m)) (by positivity)
    _ = 2 * Real.pi * L * s / (n : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hpi.ne', hnR.ne']

private theorem part4_tridiag_toeplitz (n : ℕ) (a b c : ℝ) (hn : 0 < n) (hb : 0 < b) (hc : 0 < c) :
    IsBandMatrix 1 (tridiagToeplitz n a b c) ∧
    (∀ m : Fin n, IsEigenvalue (tridiagToeplitz n a b c) (tridiagEigenval n a b c m)) ∧
    Function.Injective (tridiagEigenval n a b c) ∧
    (∀ (phi : ℂ → ℝ) (L : ℝ),
      0 ≤ L → (∀ z w : ℂ, |phi z - phi w| ≤ L * ‖z - w‖) →
      |empiricalMean (tridiagEigenval n a b c) phi - arcsineIntegral a b c phi| ≤
        2 * Real.pi * L * Real.sqrt (b * c) / (n : ℝ)) := by
  refine ⟨?_, tridiag_eigenval_isEigenvalue n a b c hn hb hc,
    tridiag_eigenval_injective n a b c hb hc,
    fun phi L hL hLip => tridiag_arcsine_rate n a b c hn hb hc phi L hL hLip⟩
  intro i j hij
  unfold tridiagToeplitz
  have h1 : ¬(i.val = j.val) := by omega
  have h2 : ¬(i.val + 1 = j.val) := by omega
  have h3 : ¬(j.val + 1 = i.val) := by omega
  simp [h1, h2, h3]

-- ============================================================================
-- Section 4: Part 5 — Non-Hermitian Boundary Sensitivity (Shift vs Perturbed)
-- ============================================================================

private theorem part5_boundary_sensitivity (n : ℕ) (hn : 2 ≤ n) :
    IsBandMatrix 1 (perturbedShift n 0) ∧
    (∀ lam : ℂ, IsEigenvalue (perturbedShift n 0) lam ↔ lam = 0) ∧
    (∀ (r : ℝ), 0 < r → ∀ m : Fin n,
      let lam : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (n : ℂ))
      IsEigenvalue (perturbedShift n ((r : ℂ) ^ n)) lam ∧ ‖lam‖ = r) := by
  have hn_pos : 0 < n := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    unfold perturbedShift
    have hne : ¬(i.val + 1 = j.val) := by omega
    simp [hne]
  · intro lam
    constructor
    · rintro ⟨v, ⟨i₀, hv₀⟩, hAv⟩
      by_contra hlam
      have hrow : ∀ i : Fin n,
          (if hi : i.val + 1 < n then v ⟨i.val + 1, hi⟩ else 0) = lam * v i := by
        intro i
        have hi_eq := congr_fun hAv i
        unfold matMulVec perturbedShift at hi_eq
        by_cases hi : i.val + 1 < n
        · let j₁ : Fin n := ⟨i.val + 1, hi⟩
          have hsum :
              (∑ j : Fin n,
                (if i.val + 1 = j.val then (1 : ℂ)
                 else if i.val + 1 = n ∧ j.val = 0 then (0 : ℂ)
                 else 0) * v j) = v j₁ := by
            rw [Finset.sum_eq_single j₁]
            · simp [j₁]
            · intro j _ hne
              have hne' : ¬(i.val + 1 = j.val) := fun h => hne (Fin.ext h.symm)
              simp [hne']
            · intro hj
              exact absurd (Finset.mem_univ j₁) hj
          rw [hsum] at hi_eq
          simpa [hi, j₁] using hi_eq
        · have hsum :
              (∑ j : Fin n,
                (if i.val + 1 = j.val then (1 : ℂ)
                 else if i.val + 1 = n ∧ j.val = 0 then (0 : ℂ)
                 else 0) * v j) = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            have hne : ¬(i.val + 1 = j.val) := by omega
            simp [hne]
          rw [hsum] at hi_eq
          simpa [hi] using hi_eq
      have hvanish : ∀ d : ℕ, (hd : d < n) → v ⟨n - 1 - d, by omega⟩ = 0 := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hlast := hrow ⟨n - 1, by omega⟩
          have hnot : ¬(n - 1 + 1 < n) := by omega
          simp only [hnot, ↓reduceDIte] at hlast
          have hzero : lam * v ⟨n - 1, by omega⟩ = 0 := hlast.symm
          exact (mul_eq_zero.mp hzero).resolve_left hlam
        | succ d ih =>
          intro hd
          have hstep := hrow ⟨n - 1 - (d + 1), by omega⟩
          have hlt : n - 1 - (d + 1) + 1 < n := by omega
          simp only [hlt, ↓reduceDIte] at hstep
          have hidx : (⟨n - 1 - (d + 1) + 1, hlt⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx, ih (by omega)] at hstep
          exact (mul_eq_zero.mp hstep.symm).resolve_left hlam
      have hi₀_eq : i₀ = ⟨n - 1 - (n - 1 - i₀.val), by omega⟩ := by
        ext; dsimp; omega
      rw [hi₀_eq] at hv₀
      exact hv₀ (hvanish (n - 1 - i₀.val) (by omega))
    · rintro rfl
      refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨⟨0, hn_pos⟩, by simp⟩, ?_⟩
      funext i
      unfold matMulVec perturbedShift
      simp only [zero_mul]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases h1 : i.val + 1 = j.val
      · have hj0 : j.val ≠ 0 := by omega
        simp [h1, hj0]
      · simp [h1]
  · intro r hr m
    dsimp only
    let lam : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (n : ℂ))
    have hnorm : ‖lam‖ = r := by
      have hexp_eq :
          2 * Real.pi * Complex.I * (m.val : ℂ) / (n : ℂ) =
            ((2 * Real.pi * (m.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      simp only [lam, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hexp_eq,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨?_, hnorm⟩
    refine ⟨fun j : Fin n => lam ^ j.val, ⟨⟨0, hn_pos⟩, by simp⟩, ?_⟩
    funext i
    unfold matMulVec perturbedShift
    by_cases hi : i.val + 1 < n
    · let j₁ : Fin n := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single j₁]
      · simp only [j₁, ↓reduceIte, one_mul, pow_succ']
        rfl
      · intro j _ hne
        have h1 : ¬(i.val + 1 = j.val) := fun h => hne (Fin.ext h.symm)
        have h2 : ¬(i.val + 1 = n ∧ j.val = 0) := by omega
        simp [h1, h2]
      · intro hj
        exact absurd (Finset.mem_univ j₁) hj
    · have hi_eq : i.val + 1 = n := by omega
      let j₀ : Fin n := ⟨0, hn_pos⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [j₀, hi_eq, hn_pos.ne', ↓reduceIte, and_self, pow_zero, mul_one]
        change (r : ℂ) ^ n = lam * lam ^ i.val
        have hpow : lam * lam ^ i.val = lam ^ n := by
          rw [← pow_succ', hi_eq]
        rw [hpow]
        simp only [lam, mul_pow, ← Complex.exp_nat_mul]
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have harg :
            (n : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (n : ℂ)) =
              (m.val : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hn_ne]
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      · intro j _ hne
        have h1 : ¬(i.val + 1 = j.val) := by omega
        have h2 : ¬(i.val + 1 = n ∧ j.val = 0) := fun h => hne (Fin.ext h.2)
        simp [h1, h2]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj

end OMA.P_mo_303773

theorem OMA.solution : type_of% @OMA.S_mo_303773.main := by
  exact ⟨fun k A M hn hM hBand hBound =>
      OMA.P_mo_303773.part1_energy_and_gershgorin k A M hn hM hBand hBound,
    fun d => OMA.P_mo_303773.part2_diag_spectrum d,
    fun w X phi mu sigmaSq hn hs hwn hws hm hv hu =>
      OMA.P_mo_303773.part3_diag_l2_convergence w X phi mu sigmaSq hn hs hwn hws hm hv hu,
    fun n a b c hn hb hc => OMA.P_mo_303773.part4_tridiag_toeplitz n a b c hn hb hc,
    fun n hn => OMA.P_mo_303773.part5_boundary_sensitivity n hn⟩
