import OMAReductions.R_mo_311964_R2

-- Step mo-311964.R2.H1: hypothesis H1 of reduction mo-311964.R2
-- Credit: @Matrikzin

/-!
# Low-dimensional cases (`d = 1, 2, 3`) of the Chebyshev-like Plücker minimax problem

We prove `OMA.R_mo_311964_R2.H1` by handling `d = 1, 2, 3` separately:
* `d = 1` (`n = 3`): `chordPairs 3 1` is both the near and far set, so `δ = 1`.
* `d = 2` (`n = 5`): the baseline matrix built from `δ = (1 - √5) / 2` (satisfying `δ² = 1 + δ`)
  has all five far coordinates equal to `δ`, and the five Plücker relations `x_i x_{i+1} = 1 + x_{i+3}`
  immediately force `x_i = δ` whenever `x_i ≤ δ < 0`.
* `d = 3` (`n = 7`): let `c ∈ (0, 1)` be the real root of `c³ + 2 c² - c - 1 = 0`. A polynomial
  baseline matrix in `c` attains `-c` on all seven far pairs. Reordering and signing columns of any
  minimizer `A` into `W` sends far pairs to near pairs `-a_i ≤ -c` and near pairs to step-2 pairs
  `= 1`. Eliminating the step-3 Plücker coordinates yields seven cyclic identities
  `1 / (a_{i+1} a_{i+2}) + 1 / a_{i+5} = a_i / a_{i+1} + a_{i+3} / a_{i+2} + a_{i+4} a_{i+6} / a_{i+5}`.
  Summing over all seven shifts and applying `u / v + v / u ≥ 2` together with
  `log(u / c) ≤ u / c - 1` forces `a_i = c` for all `i`, hence every far coordinate of `A` is `-c`.
-/

namespace OMA.P_mo_311964_R2_H1

open OMA.S_mo_311964

private lemma plucker_rel {n : ℕ} (W : Matrix (Fin 2) (Fin n) ℝ) (i j k l : Fin n) :
    pluckerCoordinate W (i, j) * pluckerCoordinate W (k, l) -
      pluckerCoordinate W (i, k) * pluckerCoordinate W (j, l) +
      pluckerCoordinate W (i, l) * pluckerCoordinate W (j, k) = 0 := by
  dsimp [pluckerCoordinate]
  ring

/-! ### Case `d = 2` (`n = 5`) -/

private lemma near_pairs_5 : chordPairs 5 1 = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)} := by
  decide

private lemma far_pairs_5 : chordPairs 5 2 = {(0, 2), (1, 3), (2, 4), (0, 3), (1, 4)} := by
  decide

private lemma exists_baseline_5 :
    ∃ B : Matrix (Fin 2) (Fin 5) ℝ,
      nearNormalized B ∧ IsGreatest (farValues 2 B) ((1 - Real.sqrt 5) / 2) := by
  let δ : ℝ := (1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hδ : δ ^ 2 = 1 + δ := by
    dsimp [δ]
    nlinarith [hsq5]
  let B : Matrix (Fin 2) (Fin 5) ℝ :=
    ![![1, 0, -1, -δ, -δ], ![0, 1, δ, δ, 1]]
  have hnear : nearNormalized B := by
    intro p hp
    rw [near_pairs_5] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals (dsimp [B, pluckerCoordinate]; linarith [hδ])
  have hfar : ∀ p ∈ chordPairs 5 2, pluckerCoordinate B p = δ := by
    intro p hp
    rw [far_pairs_5] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals (dsimp [B, pluckerCoordinate]; linarith [hδ])
  refine ⟨B, hnear, ?_, ?_⟩
  · exact ⟨(0, 2), by decide, hfar (0, 2) (by decide)⟩
  · rintro z ⟨p, hp, rfl⟩
    exact le_of_eq (hfar p hp)

private lemma dimension_five (A : Matrix (Fin 2) (Fin 5) ℝ)
    (hAmin : minimizesFarMaximum 2 A) :
    ∀ p ∈ chordPairs 5 2, pluckerCoordinate A p = (1 - Real.sqrt 5) / 2 := by
  let δ : ℝ := (1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hδ : δ ^ 2 = 1 + δ := by dsimp [δ]; nlinarith [hsq5]
  have hδ_neg : δ < 0 := by
    dsimp [δ]
    nlinarith [hsq5, Real.sqrt_nonneg 5]
  obtain ⟨B, hBN, hBG⟩ := exists_baseline_5
  obtain ⟨hA, e, he, hmin⟩ := hAmin
  have he_le : e ≤ δ := hmin B hBN δ hBG
  have hF : ∀ p ∈ chordPairs 5 2, pluckerCoordinate A p ≤ δ := fun p hp =>
    (he.2 ⟨p, hp, rfl⟩).trans he_le
  have e01 : pluckerCoordinate A (0, 1) = 1 := hA (0, 1) (by decide)
  have e12 : pluckerCoordinate A (1, 2) = 1 := hA (1, 2) (by decide)
  have e23 : pluckerCoordinate A (2, 3) = 1 := hA (2, 3) (by decide)
  have e34 : pluckerCoordinate A (3, 4) = 1 := hA (3, 4) (by decide)
  have e04 : pluckerCoordinate A (0, 4) = 1 := hA (0, 4) (by decide)
  have h02 : pluckerCoordinate A (0, 2) ≤ δ := hF (0, 2) (by decide)
  have h13 : pluckerCoordinate A (1, 3) ≤ δ := hF (1, 3) (by decide)
  have h24 : pluckerCoordinate A (2, 4) ≤ δ := hF (2, 4) (by decide)
  have h03 : pluckerCoordinate A (0, 3) ≤ δ := hF (0, 3) (by decide)
  have h14 : pluckerCoordinate A (1, 4) ≤ δ := hF (1, 4) (by decide)
  have r0123 := plucker_rel A 0 1 2 3; rw [e01, e23, e12] at r0123
  have r1234 := plucker_rel A 1 2 3 4; rw [e12, e34, e23] at r1234
  have r0234 := plucker_rel A 0 2 3 4; rw [e34, e04, e23] at r0234
  have r0134 := plucker_rel A 0 1 3 4; rw [e01, e34, e04] at r0134
  have r0124 := plucker_rel A 0 1 2 4; rw [e01, e04, e12] at r0124
  have eq03 : pluckerCoordinate A (0, 3) = δ := by nlinarith
  have eq14 : pluckerCoordinate A (1, 4) = δ := by nlinarith
  have eq02 : pluckerCoordinate A (0, 2) = δ := by nlinarith
  have eq13 : pluckerCoordinate A (1, 3) = δ := by nlinarith
  have eq24 : pluckerCoordinate A (2, 4) = δ := by nlinarith
  intro p hp
  rw [far_pairs_5] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact eq02
  · exact eq13
  · exact eq24
  · exact eq03
  · exact eq14

/-! ### Case `d = 3` (`n = 7`) -/

private lemma near_pairs_7 :
    chordPairs 7 1 = {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 6)} := by
  decide

private lemma second_pairs_7 :
    chordPairs 7 2 = {(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (0, 5), (1, 6)} := by
  decide

private lemma far_pairs_7 :
    chordPairs 7 3 = {(0, 3), (1, 4), (2, 5), (3, 6), (0, 4), (1, 5), (2, 6)} := by
  decide

private lemma exists_cubic_root : ∃ c : ℝ, 0 < c ∧ c ^ 3 + 2 * c ^ 2 - c - 1 = 0 := by
  let f : ℝ → ℝ := fun t => t ^ 3 + 2 * t ^ 2 - t - 1
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have h0 : f 0 ≤ 0 := by dsimp [f]; norm_num
  have h1 : 0 ≤ f 1 := by dsimp [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨h0, h1⟩
  obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hc_pos : 0 < c := by
    rcases lt_or_eq_of_le hc_mem.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at hfc; dsimp [f] at hfc; norm_num at hfc
  exact ⟨c, hc_pos, hfc⟩

private lemma exists_baseline_7 (c : ℝ) (hc : c ^ 3 + 2 * c ^ 2 - c - 1 = 0) :
    ∃ B : Matrix (Fin 2) (Fin 7) ℝ,
      nearNormalized B ∧ IsGreatest (farValues 3 B) (-c) := by
  let p : ℝ := c ^ 2 + c - 1
  let B : Matrix (Fin 2) (Fin 7) ℝ :=
    ![![1, 0, -1, -p, c, c, -p], ![0, 1, p, -c, -c, p, 1]]
  have hnear : nearNormalized B := by
    intro q hq
    rw [near_pairs_7] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp [B, p, pluckerCoordinate]; ring
    · dsimp [B, p, pluckerCoordinate]; ring
    · dsimp [B, p, pluckerCoordinate]; linear_combination c * hc
    · dsimp [B, p, pluckerCoordinate]; linear_combination hc
    · dsimp [B, p, pluckerCoordinate]; linear_combination hc
    · dsimp [B, p, pluckerCoordinate]; linear_combination c * hc
    · dsimp [B, p, pluckerCoordinate]; ring
  have hfar : ∀ q ∈ chordPairs 7 3, pluckerCoordinate B q = -c := by
    intro q hq
    rw [far_pairs_7] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp [B, p, pluckerCoordinate]; ring
    · dsimp [B, p, pluckerCoordinate]; ring
    · dsimp [B, p, pluckerCoordinate]; linear_combination -hc
    · dsimp [B, p, pluckerCoordinate]; linear_combination -hc
    · dsimp [B, p, pluckerCoordinate]; ring
    · dsimp [B, p, pluckerCoordinate]; ring
    · dsimp [B, p, pluckerCoordinate]; linear_combination c * hc
  refine ⟨B, hnear, ?_, ?_⟩
  · exact ⟨(0, 3), by decide, hfar (0, 3) (by decide)⟩
  · rintro z ⟨q, hq, rfl⟩
    exact le_of_eq (hfar q hq)

private lemma step7_eq {a0 a1 a2 a3 a4 a5 a6 y0 y1 y4 : ℝ}
    (h1 : 0 < a1) (h2 : 0 < a2) (h5 : 0 < a5)
    (hy0 : a1 * y0 = a0 * a2 - 1)
    (hy1 : a2 * y1 = a1 * a3 - 1)
    (hy4 : a5 * y4 = a4 * a6 - 1)
    (hrel : a0 * a3 + y4 = y0 * y1) :
    1 / (a1 * a2) + 1 / a5 = a0 / a1 + a3 / a2 + (a4 * a6) / a5 := by
  have h1ne : a1 ≠ 0 := h1.ne'
  have h2ne : a2 ≠ 0 := h2.ne'
  have h5ne : a5 ≠ 0 := h5.ne'
  have hpoly : a5 + a1 * a2 = a0 * a2 * a5 + a1 * a3 * a5 + a1 * a2 * a4 * a6 := by
    linear_combination
      (-a2 * a5 * y1) * hy0 + (a5 - a0 * a2 * a5) * hy1 +
      (a1 * a2) * hy4 + (-a1 * a2 * a5) * hrel
  field_simp [h1ne, h2ne, h5ne]
  linarith

private lemma am_gm_pair {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 2 ≤ u / v + v / u := by
  have huv : 0 < u * v := mul_pos hu hv
  rw [div_add_div _ _ hv.ne' hu.ne', le_div_iff₀ (mul_pos hv hu)]
  nlinarith [sq_nonneg (u - v)]

private lemma log_am_gm_7 {c a0 a1 a2 a3 a4 a5 a6 : ℝ} (hc : 0 < c)
    (h0 : c ≤ a0) (h1 : c ≤ a1) (h2 : c ≤ a2) (h3 : c ≤ a3)
    (h4 : c ≤ a4) (h5 : c ≤ a5) (h6 : c ≤ a6) :
    7 * c ≤ a6 * a1 / a0 + a0 * a2 / a1 + a1 * a3 / a2 + a2 * a4 / a3 +
      a3 * a5 / a4 + a4 * a6 / a5 + a5 * a0 / a6 := by
  have p0 : 0 < a0 := hc.trans_le h0
  have p1 : 0 < a1 := hc.trans_le h1
  have p2 : 0 < a2 := hc.trans_le h2
  have p3 : 0 < a3 := hc.trans_le h3
  have p4 : 0 < a4 := hc.trans_le h4
  have p5 : 0 < a5 := hc.trans_le h5
  have p6 : 0 < a6 := hc.trans_le h6
  have hstep : ∀ {u v w : ℝ}, 0 < u → 0 < v → 0 < w →
      Real.log u + Real.log w - Real.log v - Real.log c ≤ (u * w / v) / c - 1 := by
    intro u v w hu hv hw
    have hpos : 0 < u * w / v / c := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) hc.ne', Real.log_div (by positivity) hv.ne',
      Real.log_mul hu.ne' hw.ne'] at hlog
    exact hlog
  have s0 := hstep p6 p0 p1
  have s1 := hstep p0 p1 p2
  have s2 := hstep p1 p2 p3
  have s3 := hstep p2 p3 p4
  have s4 := hstep p3 p4 p5
  have s5 := hstep p4 p5 p6
  have s6 := hstep p5 p6 p0
  have l0 : Real.log c ≤ Real.log a0 := Real.log_le_log hc h0
  have l1 : Real.log c ≤ Real.log a1 := Real.log_le_log hc h1
  have l2 : Real.log c ≤ Real.log a2 := Real.log_le_log hc h2
  have l3 : Real.log c ≤ Real.log a3 := Real.log_le_log hc h3
  have l4 : Real.log c ≤ Real.log a4 := Real.log_le_log hc h4
  have l5 : Real.log c ≤ Real.log a5 := Real.log_le_log hc h5
  have l6 : Real.log c ≤ Real.log a6 := Real.log_le_log hc h6
  have hdiv : 7 ≤ (a6 * a1 / a0 + a0 * a2 / a1 + a1 * a3 / a2 + a2 * a4 / a3 +
      a3 * a5 / a4 + a4 * a6 / a5 + a5 * a0 / a6) / c := by
    have hsum : 0 ≤ (a6 * a1 / a0) / c + (a0 * a2 / a1) / c + (a1 * a3 / a2) / c +
        (a2 * a4 / a3) / c + (a3 * a5 / a4) / c + (a4 * a6 / a5) / c +
        (a5 * a0 / a6) / c - 7 := by linarith
    have hcomb : (a6 * a1 / a0 + a0 * a2 / a1 + a1 * a3 / a2 + a2 * a4 / a3 +
        a3 * a5 / a4 + a4 * a6 / a5 + a5 * a0 / a6) / c =
        (a6 * a1 / a0) / c + (a0 * a2 / a1) / c + (a1 * a3 / a2) / c +
        (a2 * a4 / a3) / c + (a3 * a5 / a4) / c + (a4 * a6 / a5) / c +
        (a5 * a0 / a6) / c := by ring
    linarith
  rwa [le_div_iff₀ hc] at hdiv

private lemma seven_cycle_rigidity (c : ℝ) (hc_pos : 0 < c)
    (hc_eq : c ^ 3 + 2 * c ^ 2 - c - 1 = 0)
    (W : Matrix (Fin 2) (Fin 7) ℝ)
    (ha : ∀ p ∈ chordPairs 7 1, pluckerCoordinate W p ≤ -c)
    (hs : ∀ p ∈ chordPairs 7 2, pluckerCoordinate W p = 1) :
    ∀ p ∈ chordPairs 7 1, pluckerCoordinate W p = -c := by
  let a0 := -pluckerCoordinate W (0, 1)
  let a1 := -pluckerCoordinate W (1, 2)
  let a2 := -pluckerCoordinate W (2, 3)
  let a3 := -pluckerCoordinate W (3, 4)
  let a4 := -pluckerCoordinate W (4, 5)
  let a5 := -pluckerCoordinate W (5, 6)
  let a6 := -pluckerCoordinate W (0, 6)
  have h0 : c ≤ a0 := by dsimp [a0]; linarith [ha (0, 1) (by decide)]
  have h1 : c ≤ a1 := by dsimp [a1]; linarith [ha (1, 2) (by decide)]
  have h2 : c ≤ a2 := by dsimp [a2]; linarith [ha (2, 3) (by decide)]
  have h3 : c ≤ a3 := by dsimp [a3]; linarith [ha (3, 4) (by decide)]
  have h4 : c ≤ a4 := by dsimp [a4]; linarith [ha (4, 5) (by decide)]
  have h5 : c ≤ a5 := by dsimp [a5]; linarith [ha (5, 6) (by decide)]
  have h6 : c ≤ a6 := by dsimp [a6]; linarith [ha (0, 6) (by decide)]
  have p0 : 0 < a0 := hc_pos.trans_le h0
  have p1 : 0 < a1 := hc_pos.trans_le h1
  have p2 : 0 < a2 := hc_pos.trans_le h2
  have p3 : 0 < a3 := hc_pos.trans_le h3
  have p4 : 0 < a4 := hc_pos.trans_le h4
  have p5 : 0 < a5 := hc_pos.trans_le h5
  have p6 : 0 < a6 := hc_pos.trans_le h6
  have e02 : pluckerCoordinate W (0, 2) = 1 := hs (0, 2) (by decide)
  have e13 : pluckerCoordinate W (1, 3) = 1 := hs (1, 3) (by decide)
  have e24 : pluckerCoordinate W (2, 4) = 1 := hs (2, 4) (by decide)
  have e35 : pluckerCoordinate W (3, 5) = 1 := hs (3, 5) (by decide)
  have e46 : pluckerCoordinate W (4, 6) = 1 := hs (4, 6) (by decide)
  have e05 : pluckerCoordinate W (0, 5) = 1 := hs (0, 5) (by decide)
  have e16 : pluckerCoordinate W (1, 6) = 1 := hs (1, 6) (by decide)
  let y0 := pluckerCoordinate W (0, 3)
  let y1 := pluckerCoordinate W (1, 4)
  let y2 := pluckerCoordinate W (2, 5)
  let y3 := pluckerCoordinate W (3, 6)
  let y4 := pluckerCoordinate W (0, 4)
  let y5 := pluckerCoordinate W (1, 5)
  let y6 := pluckerCoordinate W (2, 6)
  have q1_0 : a1 * y0 = a0 * a2 - 1 := by
    have r := plucker_rel W 0 1 2 3; rw [e02, e13] at r
    dsimp [a0, a1, a2, y0]; linarith
  have q1_1 : a2 * y1 = a1 * a3 - 1 := by
    have r := plucker_rel W 1 2 3 4; rw [e13, e24] at r
    dsimp [a1, a2, a3, y1]; linarith
  have q1_2 : a3 * y2 = a2 * a4 - 1 := by
    have r := plucker_rel W 2 3 4 5; rw [e24, e35] at r
    dsimp [a2, a3, a4, y2]; linarith
  have q1_3 : a4 * y3 = a3 * a5 - 1 := by
    have r := plucker_rel W 3 4 5 6; rw [e35, e46] at r
    dsimp [a3, a4, a5, y3]; linarith
  have q1_4 : a5 * y4 = a4 * a6 - 1 := by
    have r := plucker_rel W 0 4 5 6; rw [e05, e46] at r
    dsimp [a4, a5, a6, y4]; linarith
  have q1_5 : a6 * y5 = a5 * a0 - 1 := by
    have r := plucker_rel W 0 1 5 6; rw [e05, e16] at r
    dsimp [a5, a6, a0, y5]; linarith
  have q1_6 : a0 * y6 = a6 * a1 - 1 := by
    have r := plucker_rel W 0 1 2 6; rw [e02, e16] at r
    dsimp [a6, a0, a1, y6]; linarith
  have q2_0 : a0 * a3 + y4 = y0 * y1 := by
    have r := plucker_rel W 0 1 3 4; rw [e13] at r
    dsimp [a0, a3, y0, y1, y4]; linarith
  have q2_1 : a1 * a4 + y5 = y1 * y2 := by
    have r := plucker_rel W 1 2 4 5; rw [e24] at r
    dsimp [a1, a4, y1, y2, y5]; linarith
  have q2_2 : a2 * a5 + y6 = y2 * y3 := by
    have r := plucker_rel W 2 3 5 6; rw [e35] at r
    dsimp [a2, a5, y2, y3, y6]; linarith
  have q2_3 : a3 * a6 + y0 = y3 * y4 := by
    have r := plucker_rel W 0 3 4 6; rw [e46] at r
    dsimp [a3, a6, y3, y4, y0]; linarith
  have q2_4 : a4 * a0 + y1 = y4 * y5 := by
    have r := plucker_rel W 0 1 4 5; rw [e05] at r
    dsimp [a4, a0, y4, y5, y1]; linarith
  have q2_5 : a5 * a1 + y2 = y5 * y6 := by
    have r := plucker_rel W 1 2 5 6; rw [e16] at r
    dsimp [a5, a1, y5, y6, y2]; linarith
  have q2_6 : a6 * a2 + y3 = y6 * y0 := by
    have r := plucker_rel W 0 2 3 6; rw [e02] at r
    dsimp [a6, a2, y6, y0, y3]; linarith
  have s0 := step7_eq p1 p2 p5 q1_0 q1_1 q1_4 q2_0
  have s1 := step7_eq p2 p3 p6 q1_1 q1_2 q1_5 q2_1
  have s2 := step7_eq p3 p4 p0 q1_2 q1_3 q1_6 q2_2
  have s3 := step7_eq p4 p5 p1 q1_3 q1_4 q1_0 q2_3
  have s4 := step7_eq p5 p6 p2 q1_4 q1_5 q1_1 q2_4
  have s5 := step7_eq p6 p0 p3 q1_5 q1_6 q1_2 q2_5
  have s6 := step7_eq p0 p1 p4 q1_6 q1_0 q1_3 q2_6
  have g01 := am_gm_pair p0 p1
  have g12 := am_gm_pair p1 p2
  have g23 := am_gm_pair p2 p3
  have g34 := am_gm_pair p3 p4
  have g45 := am_gm_pair p4 p5
  have g56 := am_gm_pair p5 p6
  have g60 := am_gm_pair p6 p0
  have g7 := log_am_gm_7 hc_pos h0 h1 h2 h3 h4 h5 h6
  have hc_id : 1 / (c * c) + 1 / c = 2 + c := by
    field_simp [hc_pos.ne']
    linarith [hc_eq]
  have inv_le : ∀ {u : ℝ}, c ≤ u → 1 / u ≤ 1 / c := fun hu =>
    one_div_le_one_div_of_le hc_pos hu
  have inv_mul_le : ∀ {u v : ℝ}, c ≤ u → c ≤ v → 1 / (u * v) ≤ 1 / (c * c) := fun hu hv =>
    one_div_le_one_div_of_le (mul_pos hc_pos hc_pos)
      (mul_le_mul hu hv hc_pos.le (hc_pos.trans_le hu).le)
  have i0 := inv_le h0; have i1 := inv_le h1; have i2 := inv_le h2; have i3 := inv_le h3
  have i4 := inv_le h4; have i5 := inv_le h5; have i6 := inv_le h6
  have m01 := inv_mul_le h0 h1; have m12 := inv_mul_le h1 h2; have m23 := inv_mul_le h2 h3
  have m34 := inv_mul_le h3 h4; have m45 := inv_mul_le h4 h5; have m56 := inv_mul_le h5 h6
  have m60 := inv_mul_le h6 h0
  have eq_of_inv : ∀ {u : ℝ}, 0 < u → 1 / u = 1 / c → u = c := by
    intro u hu hinv
    have : c = u := by
      have := congrArg (fun t => t * (u * c)) hinv
      field_simp [hu.ne', hc_pos.ne'] at this
      exact this
    exact this.symm
  have hsum_ge :
      7 * (1 / (c * c) + 1 / c) ≤
        (1 / (a0 * a1) + 1 / (a1 * a2) + 1 / (a2 * a3) + 1 / (a3 * a4) +
          1 / (a4 * a5) + 1 / (a5 * a6) + 1 / (a6 * a0)) +
        (1 / a0 + 1 / a1 + 1 / a2 + 1 / a3 + 1 / a4 + 1 / a5 + 1 / a6) := by
    linarith only [s0, s1, s2, s3, s4, s5, s6, g01, g12, g23, g34, g45, g56, g60, g7, hc_id]
  have ea0 : a0 = c := eq_of_inv p0 (by
    linarith only [hsum_ge, i0, i1, i2, i3, i4, i5, i6, m01, m12, m23, m34, m45, m56, m60])
  have ea1 : a1 = c := eq_of_inv p1 (by
    linarith only [hsum_ge, i0, i1, i2, i3, i4, i5, i6, m01, m12, m23, m34, m45, m56, m60])
  have ea2 : a2 = c := eq_of_inv p2 (by
    linarith only [hsum_ge, i0, i1, i2, i3, i4, i5, i6, m01, m12, m23, m34, m45, m56, m60])
  have ea3 : a3 = c := eq_of_inv p3 (by
    linarith only [hsum_ge, i0, i1, i2, i3, i4, i5, i6, m01, m12, m23, m34, m45, m56, m60])
  have ea4 : a4 = c := eq_of_inv p4 (by
    linarith only [hsum_ge, i0, i1, i2, i3, i4, i5, i6, m01, m12, m23, m34, m45, m56, m60])
  have ea5 : a5 = c := eq_of_inv p5 (by
    linarith only [hsum_ge, i0, i1, i2, i3, i4, i5, i6, m01, m12, m23, m34, m45, m56, m60])
  have ea6 : a6 = c := eq_of_inv p6 (by
    linarith only [hsum_ge, i0, i1, i2, i3, i4, i5, i6, m01, m12, m23, m34, m45, m56, m60])
  intro p hp
  rw [near_pairs_7] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp [a0] at ea0; linarith
  · dsimp [a1] at ea1; linarith
  · dsimp [a2] at ea2; linarith
  · dsimp [a3] at ea3; linarith
  · dsimp [a4] at ea4; linarith
  · dsimp [a5] at ea5; linarith
  · dsimp [a6] at ea6; linarith

private lemma dimension_seven (A : Matrix (Fin 2) (Fin 7) ℝ)
    (hAmin : minimizesFarMaximum 3 A) :
    ∃ δ : ℝ, ∀ p ∈ chordPairs 7 3, pluckerCoordinate A p = δ := by
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_cubic_root
  obtain ⟨B, hBN, hBG⟩ := exists_baseline_7 c hc_eq
  obtain ⟨hA, e, he, hmin⟩ := hAmin
  have he_le : e ≤ -c := hmin B hBN (-c) hBG
  have hF : ∀ p ∈ chordPairs 7 3, pluckerCoordinate A p ≤ -c := fun p hp =>
    (he.2 ⟨p, hp, rfl⟩).trans he_le
  let W : Matrix (Fin 2) (Fin 7) ℝ := fun i =>
    ![A i 0, A i 3, A i 6, -A i 2, -A i 5, A i 1, A i 4]
  have ha : ∀ p ∈ chordPairs 7 1, pluckerCoordinate W p ≤ -c := by
    intro p hp
    rw [near_pairs_7] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · calc pluckerCoordinate W (0, 1) = pluckerCoordinate A (0, 3) := rfl
        _ ≤ -c := hF (0, 3) (by decide)
    · calc pluckerCoordinate W (1, 2) = pluckerCoordinate A (3, 6) := rfl
        _ ≤ -c := hF (3, 6) (by decide)
    · calc pluckerCoordinate W (2, 3) = pluckerCoordinate A (2, 6) := by
            dsimp [W, pluckerCoordinate]; ring
        _ ≤ -c := hF (2, 6) (by decide)
    · calc pluckerCoordinate W (3, 4) = pluckerCoordinate A (2, 5) := by
            dsimp [W, pluckerCoordinate]; ring
        _ ≤ -c := hF (2, 5) (by decide)
    · calc pluckerCoordinate W (4, 5) = pluckerCoordinate A (1, 5) := by
            dsimp [W, pluckerCoordinate]; ring
        _ ≤ -c := hF (1, 5) (by decide)
    · calc pluckerCoordinate W (5, 6) = pluckerCoordinate A (1, 4) := rfl
        _ ≤ -c := hF (1, 4) (by decide)
    · calc pluckerCoordinate W (0, 6) = pluckerCoordinate A (0, 4) := rfl
        _ ≤ -c := hF (0, 4) (by decide)
  have hs : ∀ p ∈ chordPairs 7 2, pluckerCoordinate W p = 1 := by
    intro p hp
    rw [second_pairs_7] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · calc pluckerCoordinate W (0, 2) = pluckerCoordinate A (0, 6) := rfl
        _ = 1 := hA (0, 6) (by decide)
    · calc pluckerCoordinate W (1, 3) = pluckerCoordinate A (2, 3) := by
            dsimp [W, pluckerCoordinate]; ring
        _ = 1 := hA (2, 3) (by decide)
    · calc pluckerCoordinate W (2, 4) = pluckerCoordinate A (5, 6) := by
            dsimp [W, pluckerCoordinate]; ring
        _ = 1 := hA (5, 6) (by decide)
    · calc pluckerCoordinate W (3, 5) = pluckerCoordinate A (1, 2) := by
            dsimp [W, pluckerCoordinate]; ring
        _ = 1 := hA (1, 2) (by decide)
    · calc pluckerCoordinate W (4, 6) = pluckerCoordinate A (4, 5) := by
            dsimp [W, pluckerCoordinate]; ring
        _ = 1 := hA (4, 5) (by decide)
    · calc pluckerCoordinate W (0, 5) = pluckerCoordinate A (0, 1) := rfl
        _ = 1 := hA (0, 1) (by decide)
    · calc pluckerCoordinate W (1, 6) = pluckerCoordinate A (3, 4) := rfl
        _ = 1 := hA (3, 4) (by decide)
  have hW := seven_cycle_rigidity c hc_pos hc_eq W ha hs
  refine ⟨-c, ?_⟩
  intro p hp
  rw [far_pairs_7] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · calc pluckerCoordinate A (0, 3) = pluckerCoordinate W (0, 1) := rfl
      _ = -c := hW (0, 1) (by decide)
  · calc pluckerCoordinate A (1, 4) = pluckerCoordinate W (5, 6) := rfl
      _ = -c := hW (5, 6) (by decide)
  · calc pluckerCoordinate A (2, 5) = pluckerCoordinate W (3, 4) := by
          dsimp [W, pluckerCoordinate]; ring
      _ = -c := hW (3, 4) (by decide)
  · calc pluckerCoordinate A (3, 6) = pluckerCoordinate W (1, 2) := rfl
      _ = -c := hW (1, 2) (by decide)
  · calc pluckerCoordinate A (0, 4) = pluckerCoordinate W (0, 6) := rfl
      _ = -c := hW (0, 6) (by decide)
  · calc pluckerCoordinate A (1, 5) = pluckerCoordinate W (4, 5) := by
          dsimp [W, pluckerCoordinate]; ring
      _ = -c := hW (4, 5) (by decide)
  · calc pluckerCoordinate A (2, 6) = pluckerCoordinate W (2, 3) := by
          dsimp [W, pluckerCoordinate]; ring
      _ = -c := hW (2, 3) (by decide)

theorem result : OMA.R_mo_311964_R2.H1 := by
  intro d hd1 hd4 A hAmin
  interval_cases d
  · exact ⟨1, fun p hp => hAmin.1 p hp⟩
  · exact ⟨(1 - Real.sqrt 5) / 2, dimension_five A hAmin⟩
  · exact dimension_seven A hAmin

end OMA.P_mo_311964_R2_H1

theorem OMA.solution : OMA.R_mo_311964_R2.H1 := OMA.P_mo_311964_R2_H1.result
