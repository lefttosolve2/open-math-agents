import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3
import Mathlib

/-!
# Bridge from Continuous-`(σ, T)` Huxley Band (`R1.H2.R3.H1`) to Rational Dyadic Bands (`R2.H2.R1.H2`)

Reduces the uniform continuous-abscissa, continuous-height Huxley band estimate
`OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H1` (`4/5 ≤ σ ≤ 1`, `T ≥ 2`) to:
* `H1`: Finite rational grid covering on `[4/5, 1]` with `ε/2` Lipschitz control of Huxley's
  exponent `σ ↦ 3(1 - σ)/(3σ - 1)`.
* `H2`: Pointwise rational dyadic band Huxley estimate on `[q, 1] × (2^k, 2^(k+1)]` (`4/5 ≤ q < 1`),
  matching `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H2`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1

open DensityHypothesis

private theorem finite_band_support {S : Set ℂ} {σ U : ℝ} (_hU : 0 ≤ U)
    (hS : S ⊆ {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ U}) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  (zetaZeroSet_finite σ U).subset fun z hz => by
    have hh := hS hz.1
    have hzero : riemannZeta z = 0 := by
      by_contra hn
      exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, hzero⟩

private theorem band_subset_le {A B : Set ℂ} {σ U : ℝ} (hU : 0 ≤ U)
    (hAB : A ⊆ B)
    (hB : B ⊆ {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ U}) :
    Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B := by
  have hFinB := finite_band_support hU hB
  have hFinA := finite_band_support hU (hAB.trans hB)
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ hFinA, finsum_mem_eq_sum _ hFinB]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨hAB hz.1, hz.2⟩

private theorem band_two_cover {σ q T : ℝ} {k : ℕ}
    (hqσ : q ≤ σ) (_hT0 : 0 < T)
    (hkLow : (2 : ℝ) ^ k ≤ T) (hkHigh : 2 * T ≤ (2 : ℝ) ^ (k + 2)) :
    Complex.zeroCountOn riemannZeta
      {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ≤
    Complex.zeroCountOn riemannZeta
      {z : ℂ | q ≤ z.re ∧ z.re ≤ 1 ∧ (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} +
    Complex.zeroCountOn riemannZeta
      {z : ℂ | q ≤ z.re ∧ q ≤ 1 ∧ z.re ≤ 1 ∧ (2 : ℝ) ^ (k + 1) < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 2)} := by
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T}
  let B1 := {z : ℂ | q ≤ z.re ∧ z.re ≤ 1 ∧ (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)}
  let B2 := {z : ℂ | q ≤ z.re ∧ q ≤ 1 ∧ z.re ≤ 1 ∧ (2 : ℝ) ^ (k + 1) < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 2)}
  let U : ℝ := (2 : ℝ) ^ (k + 2)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have h2kPos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k1Pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  let Rect := {z : ℂ | q ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ U}
  have hB1R : B1 ⊆ Rect := fun z hz =>
    ⟨hz.1, hz.2.1, h2kPos.trans hz.2.2.1,
      hz.2.2.2.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (k + 1)))⟩
  have hB2R : B2 ⊆ Rect := fun z hz =>
    ⟨hz.1, hz.2.2.1, h2k1Pos.trans hz.2.2.2.1, hz.2.2.2.2⟩
  have hAB : A ⊆ B1 ∪ B2 := by
    intro z hz
    by_cases him : z.im ≤ (2 : ℝ) ^ (k + 1)
    · exact Or.inl ⟨hqσ.trans hz.1, hz.2.1, hkLow.trans_lt hz.2.2.1, him⟩
    · exact Or.inr ⟨hqσ.trans hz.1, (hqσ.trans hz.1).trans hz.2.1, hz.2.1,
        lt_of_not_ge him, hz.2.2.2.trans hkHigh⟩
  have hDisj : Disjoint B1 B2 := Set.disjoint_left.mpr fun z h1 h2 =>
    (not_lt_of_ge h1.2.2.2) h2.2.2.2.1
  have hSub := band_subset_le hU hAB (Set.union_subset hB1R hB2R)
  have hEqUnion :
      Complex.zeroCountOn riemannZeta (B1 ∪ B2) =
        Complex.zeroCountOn riemannZeta B1 + Complex.zeroCountOn riemannZeta B2 := by
    unfold Complex.zeroCountOn
    exact finsum_mem_union' hDisj (finite_band_support hU hB1R) (finite_band_support hU hB2R)
  exact hSub.trans_eq hEqUnion

private lemma absorb_initial_dyadic_heights (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, f k ≤ C * ((2 : ℝ) ^ k) ^ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, f k ≤ C * ((2 : ℝ) ^ k) ^ a := by
  obtain ⟨C, hC, K, hK⟩ := h
  let B := ∑ k ∈ Finset.range K, |f k|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => abs_nonneg (f k))
  refine ⟨C + B, by positivity, ?_⟩
  intro k
  by_cases hk : K ≤ k
  · exact (hK k hk).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hs : |f k| ≤ B := Finset.single_le_sum (fun j _ => abs_nonneg (f j))
        (Finset.mem_range.mpr (lt_of_not_ge hk))
    have hpow : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ a := Real.one_le_rpow (one_le_pow₀ (by norm_num)) ha
    exact ((le_abs_self (f k)).trans hs).trans ((by linarith : B ≤ C + B).trans
      (le_mul_of_one_le_right (by positivity) hpow))

/-- Finite rational grid covering `[4/5, 1]` from below within exponent tolerance `ε / 2`
for Huxley's zero-density exponent `3(1 - σ)/(3σ - 1)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ S : Finset ℚ, (∀ q ∈ S, 4 / 5 ≤ q ∧ q < 1) ∧
      ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 1 →
        ∃ q ∈ S, (q : ℝ) ≤ σ ∧
          3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + ε / 2 ≤
            3 * (1 - σ) / (3 * σ - 1) + ε

/-- Pointwise eventual Huxley zero-density estimate on dyadic height bands `(2^k, 2^(k+1)]`
at rational abscissae `4/5 ≤ q < 1`. -/
def H2 : Prop :=
  ∀ q : ℚ, 4 / 5 ≤ q → q < 1 → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
          (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + δ)

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H1 := by
  classical
  intro hGrid hRat ε hε
  obtain ⟨S, hS, hCover⟩ := hGrid ε hε
  let bandCount (q : ℚ) (k : ℕ) : ℝ :=
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
        (2 : ℝ) ^ k < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ)
  have hFixed (u : {q : ℚ // q ∈ S}) :
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        bandCount u.val k ≤
          C * ((2 : ℝ) ^ k) ^ (3 * (1 - (u.val : ℝ)) / (3 * (u.val : ℝ) - 1) + ε / 2) := by
    obtain ⟨hq45, hq1⟩ := hS u.val u.property
    have hq45R : (4 / 5 : ℝ) ≤ (u.val : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hq45
    have hq1R : (u.val : ℝ) < 1 := by exact_mod_cast hq1
    have haNonneg : 0 ≤ 3 * (1 - (u.val : ℝ)) / (3 * (u.val : ℝ) - 1) + ε / 2 := by
      have hnonneg : 0 ≤ 3 * (1 - (u.val : ℝ)) / (3 * (u.val : ℝ) - 1) :=
        div_nonneg (by linarith) (by linarith)
      linarith
    exact absorb_initial_dyadic_heights (bandCount u.val) _ haNonneg
      (hRat u.val hq45 hq1 (ε / 2) (by linarith))
  choose c hc hb using hFixed
  let Ssum : ℝ := ∑ u : {q : ℚ // q ∈ S}, c u
  have hSsum : 0 ≤ Ssum := Finset.sum_nonneg fun u _ => (hc u).le
  let M : ℝ := 1 + Ssum
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one hSsum
  refine ⟨M * (1 + (2 : ℝ) ^ ((3 / 7 : ℝ) + ε)), by positivity, ?_⟩
  intro σ T hσ0 hσ1 hT
  obtain ⟨q, hqS, hqσ, hexp⟩ := hCover σ hσ0 hσ1
  let u : {q : ℚ // q ∈ S} := ⟨q, hqS⟩
  have hcuM : c u ≤ M := by
    have hle : c u ≤ Ssum :=
      Finset.single_le_sum (fun v _ => (hc v).le) (Finset.mem_univ u)
    exact hle.trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨k, hkLow, hkUp⟩ := exists_nat_pow_near (by linarith : 1 ≤ T) (by norm_num : (1 : ℝ) < 2)
  have hkHigh : 2 * T ≤ (2 : ℝ) ^ (k + 2) := by
    rw [pow_succ ((2 : ℝ)) (k + 1), mul_comm ((2 : ℝ) ^ (k + 1)) 2]
    linarith
  have hq45R : (4 / 5 : ℝ) ≤ (q : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (hS q hqS).1
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast (hS q hqS).2
  have hCovNat := band_two_cover hqσ (by linarith : 0 < T) hkLow hkHigh
  have hSetEq :
      {z : ℂ | (q : ℝ) ≤ z.re ∧ (q : ℝ) ≤ 1 ∧ z.re ≤ 1 ∧
        (2 : ℝ) ^ (k + 1) < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 2)} =
      {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧
        (2 : ℝ) ^ (k + 1) < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 2)} := by
    ext z
    simp only [Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hq1R.le, h.2⟩⟩
  rw [hSetEq] at hCovNat
  have hCovReal :
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
      bandCount q k + bandCount q (k + 1) := by
    dsimp only [bandCount]
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hCovNat
  let aq : ℝ := 3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) + ε / 2
  let aσ : ℝ := 3 * (1 - σ) / (3 * σ - 1) + ε
  have haqNonneg : 0 ≤ aq := by
    have : 0 ≤ 3 * (1 - (q : ℝ)) / (3 * (q : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    dsimp [aq]; linarith
  have haσUpper : aσ ≤ 3 / 7 + ε := by
    have h1 : 3 * (1 - σ) / (3 * σ - 1) ≤ 3 / 7 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 3 * σ - 1) (by norm_num : (0 : ℝ) < 7)]
      nlinarith
    dsimp [aσ]; linarith
  have haqUpper : aq ≤ 3 / 7 + ε := hexp.trans haσUpper
  have hb0 : bandCount q k ≤ M * ((2 : ℝ) ^ k) ^ aq :=
    (hb u k).trans (mul_le_mul_of_nonneg_right hcuM (by positivity))
  have hb1 : bandCount q (k + 1) ≤ M * (2 : ℝ) ^ aq * ((2 : ℝ) ^ k) ^ aq := by
    calc
      bandCount q (k + 1) ≤ M * ((2 : ℝ) ^ (k + 1)) ^ aq :=
        (hb u (k + 1)).trans (mul_le_mul_of_nonneg_right hcuM (by positivity))
      _ = M * (2 : ℝ) ^ aq * ((2 : ℝ) ^ k) ^ aq := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
        ring
  have hPow2 : (2 : ℝ) ^ aq ≤ (2 : ℝ) ^ ((3 / 7 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) haqUpper
  have hPowT : ((2 : ℝ) ^ k) ^ aq ≤ T ^ aσ := by
    calc
      ((2 : ℝ) ^ k) ^ aq ≤ T ^ aq := Real.rpow_le_rpow (by positivity) hkLow haqNonneg
      _ ≤ T ^ aσ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ T) hexp
  calc
    (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ)
      ≤ bandCount q k + bandCount q (k + 1) := hCovReal
    _ ≤ M * ((2 : ℝ) ^ k) ^ aq + M * (2 : ℝ) ^ aq * ((2 : ℝ) ^ k) ^ aq := add_le_add hb0 hb1
    _ = M * (1 + (2 : ℝ) ^ aq) * ((2 : ℝ) ^ k) ^ aq := by ring
    _ ≤ M * (1 + (2 : ℝ) ^ ((3 / 7 : ℝ) + ε)) * T ^ aσ := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith) hM.le)
        hPowT (by positivity) (by positivity)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1
