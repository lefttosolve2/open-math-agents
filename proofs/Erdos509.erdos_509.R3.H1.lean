import OMAReductions.R_Erdos509_erdos_509_R3

/-!
Elementary proof of `Erdos509.erdos_509.R3.H1` (monic complex polynomials of degree at most three).
-/

-- Step Erdos509.erdos_509.R3.H1: hypothesis H1 of reduction Erdos509.erdos_509.R3
-- Credit: @Deathtr0yer

namespace OMA.P_Erdos509_erdos_509_R3_H1

open Polynomial

private lemma cover_of_fin {k : ℕ} {S : Set ℂ} (C : Fin k → ℂ) (R : Fin k → ℝ)
    (hpos : ∀ i, 0 < R i) (hsum : ∑ i, R i ≤ 2)
    (hcov : ∀ z ∈ S, ∃ i, ‖z - C i‖ ≤ R i) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover S 2 ι) := by
  refine ⟨Fin k, ⟨⟨C, R, ?_, (hasSum_fintype R).summable, ?_, hpos⟩⟩⟩
  · intro z hz
    obtain ⟨i, hi⟩ := hcov z hz
    exact Set.mem_iUnion.mpr ⟨i, by simpa [Metric.mem_closedBall, dist_eq_norm] using hi⟩
  · rw [tsum_fintype]
    exact hsum

private lemma monic_linear_factor (f : ℂ[X]) (hm : f.Monic) (hd : 0 < f.natDegree) :
    ∃ (a : ℂ) (q : ℂ[X]), q.Monic ∧ q.natDegree = f.natDegree - 1 ∧ f = (X - C a) * q := by
  have hdeg : f.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f hdeg
  have hdvd : X - C a ∣ f := Polynomial.dvd_iff_isRoot.mpr ha
  obtain ⟨q, hq⟩ := hdvd
  have hXa_monic : (X - C a : ℂ[X]).Monic := Polynomial.monic_X_sub_C a
  have hq_monic : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hm.leadingCoeff, Polynomial.leadingCoeff_mul, hXa_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  have hXa_ne : (X - C a : ℂ[X]) ≠ 0 := hXa_monic.ne_zero
  have hnd : f.natDegree = 1 + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hXa_ne hq_ne, Polynomial.natDegree_X_sub_C]
  exact ⟨a, q, hq_monic, by omega, hq⟩

private lemma monic_deg_one (f : ℂ[X]) (hm : f.Monic) (hd : f.natDegree = 1) :
    ∃ a : ℂ, f = X - C a := by
  obtain ⟨a, q, hqm, hqd, hfq⟩ := monic_linear_factor f hm (by omega)
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm (by omega)
  exact ⟨a, by simpa [hq1] using hfq⟩

private lemma monic_deg_two (f : ℂ[X]) (hm : f.Monic) (hd : f.natDegree = 2) :
    ∃ a b : ℂ, f = (X - C a) * (X - C b) := by
  obtain ⟨a, q, hqm, hqd, hfq⟩ := monic_linear_factor f hm (by omega)
  obtain ⟨b, rfl⟩ := monic_deg_one q hqm (by omega)
  exact ⟨a, b, hfq⟩

private lemma monic_deg_three (f : ℂ[X]) (hm : f.Monic) (hd : f.natDegree = 3) :
    ∃ a b c : ℂ, f = (X - C a) * (X - C b) * (X - C c) := by
  obtain ⟨a, q, hqm, hqd, hfq⟩ := monic_linear_factor f hm (by omega)
  obtain ⟨b, c, rfl⟩ := monic_deg_two q hqm (by omega)
  exact ⟨a, b, c, by rw [hfq, mul_assoc]⟩

private lemma cover_deg_one (a : ℂ) :
    ∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖z - a‖ ≤ 1} 2 ι) :=
  cover_of_fin ![a] ![1]
    (fun i => by fin_cases i; norm_num)
    (by norm_num [Fin.sum_univ_one])
    (fun z hz => ⟨0, by simpa using hz⟩)

private lemma cover_deg_two (a b : ℂ) :
    ∃ ι : Type,
      Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖(z - a) * (z - b)‖ ≤ 1} 2 ι) := by
  refine cover_of_fin ![a, b] ![1, 1]
    (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) ?_
  intro z hz
  change ‖(z - a) * (z - b)‖ ≤ 1 at hz
  rw [norm_mul] at hz
  by_contra h
  push Not at h
  have h0 : 1 < ‖z - a‖ := by simpa using h 0
  have h1 : 1 < ‖z - b‖ := by simpa using h 1
  nlinarith only [hz, h0, h1]

private lemma three_disc_contra {x y w : ℝ}
    (hx : (2 : ℝ) / 3 < x) (hxy : x ≤ y) (hxw : x ≤ w)
    (h1 : 2 < x + y) (h2 : 2 < x + w) : 1 < x * y * w := by
  by_cases hx1 : 1 ≤ x
  · have hy : 1 < y := by linarith
    have hw : 1 < w := by linarith
    have hyw : 1 < y * w := by nlinarith only [hy, hw]
    nlinarith only [hx1, hyw]
  · push Not at hx1
    have hy : 2 - x < y := by linarith
    have hw : 2 - x < w := by linarith
    have h2x : 0 < 2 - x := by linarith
    have hprod : x * (2 - x) * (2 - x) < x * y * w := by
      have h1' : (2 - x) * (2 - x) < y * w := by nlinarith only [hy, hw, h2x]
      nlinarith only [hx, h1']
    have hpoly : 1 < x * (2 - x) * (2 - x) := by
      have hpos2 : 0 < 3 * x - x ^ 2 - 1 := by nlinarith only [hx, hx1]
      have hneg : 0 < (1 - x) * (3 * x - x ^ 2 - 1) := by nlinarith only [hx1, hpos2]
      nlinarith only [hneg]
    linarith

private lemma cover_deg_three_spread (a b c : ℂ)
    (hab : 2 < ‖a - b‖) (hac : 2 < ‖a - c‖) (hbc : 2 < ‖b - c‖) :
    ∃ ι : Type,
      Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖(z - a) * (z - b) * (z - c)‖ ≤ 1} 2 ι) := by
  refine cover_of_fin ![a, b, c] ![(2 : ℝ) / 3, (2 : ℝ) / 3, (2 : ℝ) / 3]
    (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num) ?_
  intro z hz
  change ‖(z - a) * (z - b) * (z - c)‖ ≤ 1 at hz
  rw [norm_mul, norm_mul] at hz
  by_contra h
  push Not at h
  have ha : (2 : ℝ) / 3 < ‖z - a‖ := by simpa using h 0
  have hb : (2 : ℝ) / 3 < ‖z - b‖ := by simpa using h 1
  have hc : (2 : ℝ) / 3 < ‖z - c‖ := by simpa using h 2
  have tri_ab : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
    have heq : a - b = (z - b) - (z - a) := by ring
    rw [heq]
    calc ‖(z - b) - (z - a)‖ ≤ ‖z - b‖ + ‖z - a‖ := norm_sub_le _ _
      _ = ‖z - a‖ + ‖z - b‖ := add_comm _ _
  have tri_ac : ‖a - c‖ ≤ ‖z - a‖ + ‖z - c‖ := by
    have heq : a - c = (z - c) - (z - a) := by ring
    rw [heq]
    calc ‖(z - c) - (z - a)‖ ≤ ‖z - c‖ + ‖z - a‖ := norm_sub_le _ _
      _ = ‖z - a‖ + ‖z - c‖ := add_comm _ _
  have tri_bc : ‖b - c‖ ≤ ‖z - b‖ + ‖z - c‖ := by
    have heq : b - c = (z - c) - (z - b) := by ring
    rw [heq]
    calc ‖(z - c) - (z - b)‖ ≤ ‖z - c‖ + ‖z - b‖ := norm_sub_le _ _
      _ = ‖z - b‖ + ‖z - c‖ := add_comm _ _
  rcases le_total ‖z - a‖ ‖z - b‖ with hab' | hba'
  · rcases le_total ‖z - a‖ ‖z - c‖ with hac' | hca'
    · have := three_disc_contra ha hab' hac' (by linarith) (by linarith)
      linarith
    · have := three_disc_contra hc hca' (le_trans hca' hab') (by linarith) (by linarith)
      linarith [show ‖z - c‖ * ‖z - a‖ * ‖z - b‖ = ‖z - a‖ * ‖z - b‖ * ‖z - c‖ by ring]
  · rcases le_total ‖z - b‖ ‖z - c‖ with hbc' | hcb'
    · have := three_disc_contra hb hba' hbc' (by linarith) (by linarith)
      linarith [show ‖z - b‖ * ‖z - a‖ * ‖z - c‖ = ‖z - a‖ * ‖z - b‖ * ‖z - c‖ by ring]
    · have := three_disc_contra hc (le_trans hcb' hba') hcb' (by linarith) (by linarith)
      linarith [show ‖z - c‖ * ‖z - a‖ * ‖z - b‖ = ‖z - a‖ * ‖z - b‖ * ‖z - c‖ by ring]

private lemma two_disc_contra {U V : ℝ}
    (hU : (8 : ℝ) / 5 < U) (hV : (2 : ℝ) / 5 < V) (hUV : (23 : ℝ) / 10 < U + V) :
    1 < (U ^ 2 - 1) * V := by
  by_cases hU19 : (19 : ℝ) / 10 ≤ U
  · have hU2 : (261 : ℝ) / 100 ≤ U ^ 2 - 1 := by nlinarith only [hU19]
    nlinarith only [hU2, hV]
  · push Not at hU19
    have hV' : (23 : ℝ) / 10 - U < V := by linarith
    have hU2 : 0 < U ^ 2 - 1 := by nlinarith only [hU]
    have h1 : (U ^ 2 - 1) * ((23 : ℝ) / 10 - U) < (U ^ 2 - 1) * V := by nlinarith only [hU2, hV']
    have h2 : (U ^ 2 - 1) * ((23 : ℝ) / 10 - U) - 1 =
        (U - 8 / 5) * (19 / 10 - U) * (U + 6 / 5) + 4 / 25 * (19 / 10 - U) + 11 / 250 := by
      ring
    have h3 : 0 < (U - 8 / 5) * (19 / 10 - U) * (U + 6 / 5) := by positivity
    linarith

private lemma norm_sq_eq_normSq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  rw [Complex.normSq_eq_norm_sq]

private lemma cover_deg_three_ordered (a b c : ℂ)
    (hab_ac : ‖a - b‖ ≤ ‖a - c‖) (hab_bc : ‖a - b‖ ≤ ‖b - c‖) :
    ∃ ι : Type,
      Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖(z - a) * (z - b) * (z - c)‖ ≤ 1} 2 ι) := by
  set m : ℂ := (a + b) / 2
  set u : ℂ := (a - b) / 2
  set w : ℂ := c - m
  set h : ℝ := ‖u‖
  set D : ℝ := ‖w‖
  have ha_eq : a = m + u := by simp only [m, u]; ring
  have hb_eq : b = m - u := by simp only [m, u]; ring
  have hc_eq : c = m + w := by simp only [m, w]; ring
  have hab_eq : ‖a - b‖ = 2 * h := by
    have : a - b = (2 : ℂ) * u := by simp only [u]; ring
    rw [this, norm_mul, Complex.norm_ofNat]
  have hwu1 : 2 * h ≤ ‖w - u‖ := by
    have : w - u = c - a := by rw [ha_eq, hc_eq]; ring
    rw [this, norm_sub_rev, ← hab_eq]
    exact hab_ac
  have hwu2 : 2 * h ≤ ‖w + u‖ := by
    have : w + u = c - b := by rw [hb_eq, hc_eq]; ring
    rw [this, norm_sub_rev, ← hab_eq]
    exact hab_bc
  by_cases hh : 1 < h
  · exact cover_deg_three_spread a b c (by linarith) (by linarith) (by linarith)
  push Not at hh
  by_cases hD : (23 : ℝ) / 10 < D
  · -- Two-disc cover: B(m, 8/5) U B(c, 2/5)
    refine cover_of_fin ![m, c] ![(8 : ℝ) / 5, (2 : ℝ) / 5]
      (fun i => by fin_cases i <;> norm_num)
      (by norm_num [Fin.sum_univ_two]) ?_
    intro z hz
    change ‖(z - a) * (z - b) * (z - c)‖ ≤ 1 at hz
    rw [norm_mul] at hz
    by_contra hcov
    push Not at hcov
    have hU : (8 : ℝ) / 5 < ‖z - m‖ := by simpa using hcov 0
    have hV : (2 : ℝ) / 5 < ‖z - c‖ := by simpa using hcov 1
    have hUV : D ≤ ‖z - m‖ + ‖z - c‖ := by
      have heq : w = (z - m) - (z - c) := by simp only [w]; ring
      calc D = ‖(z - m) - (z - c)‖ := by rw [← heq]
        _ ≤ ‖z - m‖ + ‖z - c‖ := norm_sub_le _ _
    have hquad : ‖z - m‖ ^ 2 - 1 ≤ ‖(z - a) * (z - b)‖ := by
      have heq : (z - a) * (z - b) = (z - m) ^ 2 - u ^ 2 := by rw [ha_eq, hb_eq]; ring
      rw [heq]
      have h1 : ‖(z - m) ^ 2‖ - ‖u ^ 2‖ ≤ ‖(z - m) ^ 2 - u ^ 2‖ := norm_sub_norm_le _ _
      rw [norm_pow, norm_pow] at h1
      have hh0 : 0 ≤ h := norm_nonneg u
      nlinarith only [h1, hh, hh0]
    have hcontra : 1 < (‖z - m‖ ^ 2 - 1) * ‖z - c‖ :=
      two_disc_contra hU hV (by linarith)
    have hVpos : 0 < ‖z - c‖ := by linarith
    nlinarith only [hz, hquad, hcontra, hVpos]
  · -- One-disc cover: B((a+b+c)/3, 2)
    push Not at hD
    set g : ℂ := m + w / 3
    set p : ℂ := -(u ^ 2 + w ^ 2 / 3)
    set q : ℂ := (2 * w / 3) * (u ^ 2 - w ^ 2 / 9)
    set t : ℝ := u.re * w.re + u.im * w.im
    have h0h : 0 ≤ h := norm_nonneg u
    have h0D : 0 ≤ D := norm_nonneg w
    have hnorm_u : h ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [norm_sq_eq_normSq, Complex.normSq_apply]; ring
    have hnorm_w : D ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [norm_sq_eq_normSq, Complex.normSq_apply]; ring
    have hsub_sq : ‖w - u‖ ^ 2 = D ^ 2 + h ^ 2 - 2 * t := by
      rw [norm_sq_eq_normSq, Complex.normSq_apply, hnorm_u, hnorm_w]
      simp only [Complex.sub_re, Complex.sub_im, t]; ring
    have hadd_sq : ‖w + u‖ ^ 2 = D ^ 2 + h ^ 2 + 2 * t := by
      rw [norm_sq_eq_normSq, Complex.normSq_apply, hnorm_u, hnorm_w]
      simp only [Complex.add_re, Complex.add_im, t]; ring
    have ht1 : 2 * t ≤ D ^ 2 - 3 * h ^ 2 := by
      have : (2 * h) ^ 2 ≤ ‖w - u‖ ^ 2 := by nlinarith only [hwu1, h0h]
      linarith only [this, hsub_sq]
    have ht2 : -(2 * t) ≤ D ^ 2 - 3 * h ^ 2 := by
      have : (2 * h) ^ 2 ≤ ‖w + u‖ ^ 2 := by nlinarith only [hwu2, h0h]
      linarith only [this, hadd_sq]
    have h3hD : 3 * h ^ 2 ≤ D ^ 2 := by linarith only [ht1, ht2]
    have h4t2 : 4 * t ^ 2 ≤ (D ^ 2 - 3 * h ^ 2) ^ 2 := by nlinarith only [ht1, ht2]
    have hp_sq : ‖p‖ ^ 2 = h ^ 4 + D ^ 4 / 9 + (2 / 3) * (2 * t ^ 2 - h ^ 2 * D ^ 2) := by
      rw [norm_sq_eq_normSq, Complex.normSq_apply]
      have hre : p.re = -((u.re ^ 2 - u.im ^ 2) + (w.re ^ 2 - w.im ^ 2) / 3) := by
        simp only [p, sq, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]
      have him : p.im = -(2 * u.re * u.im + 2 * w.re * w.im / 3) := by
        simp only [p, sq, Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.div_ofNat_im]
        ring
      have h4 : h ^ 4 = (h ^ 2) ^ 2 := by ring
      have D4 : D ^ 4 = (D ^ 2) ^ 2 := by ring
      rw [h4, D4, hre, him, hnorm_u, hnorm_w]
      simp only [t]
      ring
    have hp_b1 : ‖p‖ ≤ (2 / 3) * (D ^ 2 - 3 * h ^ 2) := by
      have hsq : ‖p‖ ^ 2 ≤ ((2 / 3) * (D ^ 2 - 3 * h ^ 2)) ^ 2 := by
        have hident : ((2 / 3) * (D ^ 2 - 3 * h ^ 2)) ^ 2 -
            (h ^ 4 + D ^ 4 / 9 + (2 / 3) * (2 * t ^ 2 - h ^ 2 * D ^ 2)) =
            (1 / 3) * ((D ^ 2 - 3 * h ^ 2) ^ 2 - 4 * t ^ 2) := by ring
        linarith only [hp_sq, h4t2, hident]
      have hnonneg : 0 ≤ (2 / 3) * (D ^ 2 - 3 * h ^ 2) := by linarith only [h3hD]
      nlinarith only [hsq, hnonneg, norm_nonneg p]
    have hp_b2 : ‖p‖ ≤ h ^ 2 + D ^ 2 / 3 := by
      have h1 : ‖p‖ = ‖u ^ 2 + w ^ 2 / 3‖ := by simp only [p, norm_neg]
      rw [h1]
      calc ‖u ^ 2 + w ^ 2 / 3‖ ≤ ‖u ^ 2‖ + ‖w ^ 2 / 3‖ := norm_add_le _ _
        _ = h ^ 2 + D ^ 2 / 3 := by
          rw [norm_div, norm_pow, norm_pow, Complex.norm_ofNat]
    have hq_b : ‖q‖ ≤ (2 / 3) * D * (h ^ 2 + D ^ 2 / 9) := by
      have h1 : ‖q‖ = ((2 / 3) * D) * ‖u ^ 2 - w ^ 2 / 9‖ := by
        simp only [q, norm_mul, norm_div, Complex.norm_ofNat]
        ring
      rw [h1]
      have h2 : ‖u ^ 2 - w ^ 2 / 9‖ ≤ h ^ 2 + D ^ 2 / 9 := by
        calc ‖u ^ 2 - w ^ 2 / 9‖ ≤ ‖u ^ 2‖ + ‖w ^ 2 / 9‖ := norm_sub_le _ _
          _ = h ^ 2 + D ^ 2 / 9 := by
            rw [norm_div, norm_pow, norm_pow, Complex.norm_ofNat]
      nlinarith only [h0D, h2]
    have h2pq_step : 2 * ‖p‖ + ‖q‖ ≤ (8 / 9) * D ^ 2 + (4 / 27) * D ^ 3 := by
      by_cases hA : h ^ 2 ≤ D ^ 2 / 9
      · have hq2 : ‖q‖ ≤ (4 / 27) * D ^ 3 := by nlinarith only [hq_b, hA, h0D]
        linarith only [hp_b2, hA, hq2]
      · push Not at hA
        have hcoef : 0 ≤ 4 - (2 / 3) * D := by linarith only [hD]
        have hmul : (4 - (2 / 3) * D) * (D ^ 2 / 9) ≤ (4 - (2 / 3) * D) * h ^ 2 := by
          nlinarith only [hcoef, hA]
        linarith only [hp_b1, hq_b, hmul]
    have h2pq : 2 * ‖p‖ + ‖q‖ < 7 := by
      have hD2 : D ^ 2 ≤ (23 / 10 : ℝ) ^ 2 := by nlinarith only [h0D, hD]
      have hD3 : D ^ 3 ≤ (23 / 10 : ℝ) ^ 3 := by nlinarith only [h0D, hD, hD2]
      linarith only [h2pq_step, hD2, hD3]
    refine cover_of_fin ![g] ![2]
      (fun i => by fin_cases i; norm_num)
      (by norm_num [Fin.sum_univ_one]) ?_
    intro z hz
    change ‖(z - a) * (z - b) * (z - c)‖ ≤ 1 at hz
    refine ⟨0, ?_⟩
    simp only [Matrix.cons_val_zero]
    by_contra hzg
    push Not at hzg
    set r : ℝ := ‖z - g‖
    have hdep : (z - a) * (z - b) * (z - c) = (z - g) ^ 3 + p * (z - g) + q := by
      rw [ha_eq, hb_eq, hc_eq]
      simp only [g, p, q]
      ring
    have hlow : r ^ 3 - ‖p‖ * r - ‖q‖ ≤ ‖(z - a) * (z - b) * (z - c)‖ := by
      rw [hdep]
      have h1 : ‖(z - g) ^ 3‖ - ‖p * (z - g) + q‖ ≤ ‖(z - g) ^ 3 + p * (z - g) + q‖ := by
        have ht := norm_sub_norm_le ((z - g) ^ 3) (-(p * (z - g) + q))
        rw [norm_neg, sub_neg_eq_add, ← add_assoc] at ht
        exact ht
      have h2 : ‖p * (z - g) + q‖ ≤ ‖p‖ * r + ‖q‖ := by
        calc ‖p * (z - g) + q‖ ≤ ‖p * (z - g)‖ + ‖q‖ := norm_add_le _ _
          _ = ‖p‖ * r + ‖q‖ := by rw [norm_mul]
      rw [norm_pow] at h1
      linarith only [h1, h2]
    have hp_lt : ‖p‖ < 4 := by linarith only [h2pq, norm_nonneg q]
    have hbig : 1 < r ^ 3 - ‖p‖ * r - ‖q‖ := by
      have hfact : r ^ 3 - ‖p‖ * r - ‖q‖ - 1 =
          (r - 2) * (r ^ 2 + 2 * r + 4 - ‖p‖) + (7 - 2 * ‖p‖ - ‖q‖) := by ring
      have ht_pos : 0 < (r - 2) * (r ^ 2 + 2 * r + 4 - ‖p‖) := by nlinarith only [hzg, hp_lt]
      linarith only [hfact, ht_pos, h2pq]
    linarith only [hz, hlow, hbig]

private lemma cover_deg_three_perm_bca (a b c : ℂ) :
    {z : ℂ | ‖(z - a) * (z - b) * (z - c)‖ ≤ 1} =
      {z : ℂ | ‖(z - b) * (z - c) * (z - a)‖ ≤ 1} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  rw [show (z - a) * (z - b) * (z - c) = (z - b) * (z - c) * (z - a) by ring]

private lemma cover_deg_three_perm_acb (a b c : ℂ) :
    {z : ℂ | ‖(z - a) * (z - b) * (z - c)‖ ≤ 1} =
      {z : ℂ | ‖(z - a) * (z - c) * (z - b)‖ ≤ 1} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  rw [show (z - a) * (z - b) * (z - c) = (z - a) * (z - c) * (z - b) by ring]

private lemma cover_deg_three (a b c : ℂ) :
    ∃ ι : Type,
      Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖(z - a) * (z - b) * (z - c)‖ ≤ 1} 2 ι) := by
  rcases le_total ‖a - b‖ ‖a - c‖ with hab_ac | hac_ab
  · rcases le_total ‖a - b‖ ‖b - c‖ with hab_bc | hbc_ab
    · exact cover_deg_three_ordered a b c hab_ac hab_bc
    · rw [cover_deg_three_perm_bca]
      exact cover_deg_three_ordered b c a
        (by rw [norm_sub_rev b a]; exact hbc_ab)
        (by rw [norm_sub_rev c a]; exact le_trans hbc_ab hab_ac)
  · rcases le_total ‖a - c‖ ‖b - c‖ with hac_bc | hbc_ac
    · rw [cover_deg_three_perm_acb]
      exact cover_deg_three_ordered a c b hac_ab (by rw [norm_sub_rev c b]; exact hac_bc)
    · rw [cover_deg_three_perm_bca]
      exact cover_deg_three_ordered b c a
        (by rw [norm_sub_rev b a]; exact le_trans hbc_ac hac_ab)
        (by rw [norm_sub_rev c a]; exact hbc_ac)

end OMA.P_Erdos509_erdos_509_R3_H1

theorem OMA.solution : OMA.R_Erdos509_erdos_509_R3.H1 := by
  intro f hm hne hle
  have h13 : f.natDegree = 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3 := by omega
  rcases h13 with h1 | h2 | h3
  · obtain ⟨a, rfl⟩ := OMA.P_Erdos509_erdos_509_R3_H1.monic_deg_one f hm h1
    simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
      OMA.P_Erdos509_erdos_509_R3_H1.cover_deg_one a
  · obtain ⟨a, b, rfl⟩ := OMA.P_Erdos509_erdos_509_R3_H1.monic_deg_two f hm h2
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
      OMA.P_Erdos509_erdos_509_R3_H1.cover_deg_two a b
  · obtain ⟨a, b, c, rfl⟩ := OMA.P_Erdos509_erdos_509_R3_H1.monic_deg_three f hm h3
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
      OMA.P_Erdos509_erdos_509_R3_H1.cover_deg_three a b c
