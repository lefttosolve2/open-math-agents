import OMAStatements.S_mo_320579

-- Problem: Can the orbit with respect to a rotation on the torus hit an algebraic variety infinitely often?
-- Upstream: formal-conjectures statements/mo-320579.lean:0 (declaration OMA.S_mo_320579.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo320579B

open OMA.S_mo_320579

private noncomputable def alphaVec : Fin 3 → ℝ :=
  ![Real.sqrt 2, -Real.sqrt 3, Real.sqrt 6]

private noncomputable def polyF : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 2 ^ 2 -
    (MvPolynomial.C (Real.sqrt 2) * MvPolynomial.X 1 +
      MvPolynomial.C (Real.sqrt 3) * MvPolynomial.X 0) ^ 2 + 1

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := by
  norm_num

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := by
  norm_num

private lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_bounds : (14142 : ℝ) / 10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma sqrt3_bounds :
    (1732050 : ℝ) / 1000000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1732051 / 1000000 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private lemma polyF_ne_zero : polyF ≠ 0 := by
  intro h
  have h0 : MvPolynomial.eval (0 : Fin 3 → ℝ) polyF = 0 := by
    rw [h, map_zero]
  simp [polyF] at h0

private lemma irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  simpa using Nat.prime_three.irrational_sqrt

private lemma irrational_sqrt_six : Irrational (Real.sqrt 6) := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have h : r ≤ 2 ∨ 3 ≤ r := by omega
  rcases h with h | h <;> nlinarith

private lemma rat_sq_ne_of_irrational_sqrt {n : ℕ} (hn : Irrational (Real.sqrt n)) (q : ℚ) :
    q ^ 2 ≠ (n : ℚ) := by
  intro hq
  apply hn
  refine ⟨|q|, ?_⟩
  have h1 : ((|q| : ℚ) : ℝ) ^ 2 = (n : ℝ) := by
    have : (|q| : ℚ) ^ 2 = (n : ℚ) := by rw [sq_abs, hq]
    exact_mod_cast this
  have h2 : 0 ≤ ((|q| : ℚ) : ℝ) := by positivity
  rw [← Real.sqrt_sq h2, h1]

private lemma rat_add_sqrt2_eq_zero {u v : ℚ}
    (h : (u : ℝ) + (v : ℝ) * Real.sqrt 2 = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    apply irrational_sqrt_two
    refine ⟨-u / v, ?_⟩
    have hv' : (v : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hv
    push_cast
    field_simp
    linarith

private lemma linearIndependent_alpha :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) alphaVec : Fin 4 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg4 : (g 0 : ℝ) * 1 + (g 1 : ℝ) * Real.sqrt 2 +
      (g 2 : ℝ) * (-Real.sqrt 3) + (g 3 : ℝ) * Real.sqrt 6 = 0 := by
    have hsum : ∑ i : Fin 4, g i • (Fin.cons (1 : ℝ) alphaVec : Fin 4 → ℝ) i = 0 := hg
    rw [Fin.sum_univ_four] at hsum
    simpa [Rat.smul_def, alphaVec] using hsum
  set q0 := g 0
  set q1 := g 1
  set q2 := g 2
  set q3 := g 3
  have hrel : (q0 : ℝ) + (q1 : ℝ) * Real.sqrt 2 =
      ((q2 : ℝ) - (q3 : ℝ) * Real.sqrt 2) * Real.sqrt 3 := by
    rw [sqrt6_eq] at hg4
    linarith
  by_cases h23 : q2 = 0 ∧ q3 = 0
  · rcases h23 with ⟨hq2, hq3⟩
    have h01 : (q0 : ℝ) + (q1 : ℝ) * Real.sqrt 2 = 0 := by
      rw [hq2, hq3] at hrel
      simpa using hrel
    rcases rat_add_sqrt2_eq_zero h01 with ⟨hq0, hq1⟩
    intro i
    fin_cases i <;> assumption
  · exfalso
    have hd : q2 ^ 2 - 2 * q3 ^ 2 ≠ 0 := by
      intro h0
      by_cases hq3 : q3 = 0
      · rw [hq3] at h0
        have hq2 : q2 = 0 := by nlinarith
        exact h23 ⟨hq2, hq3⟩
      · have hsq : (q2 / q3) ^ 2 = (2 : ℚ) := by
          field_simp
          linarith
        exact rat_sq_ne_of_irrational_sqrt (by simpa using irrational_sqrt_two) (q2 / q3) hsq
    set d : ℚ := q2 ^ 2 - 2 * q3 ^ 2
    set a : ℚ := (q0 * q2 + 2 * q1 * q3) / d
    set b : ℚ := (q0 * q3 + q1 * q2) / d
    have hmul : ((d : ℚ) : ℝ) * Real.sqrt 3 =
        ((q0 * q2 + 2 * q1 * q3 : ℚ) : ℝ) + ((q0 * q3 + q1 * q2 : ℚ) : ℝ) * Real.sqrt 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
      simp only [d, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]
      linear_combination (-(q2 : ℝ) - (q3 : ℝ) * Real.sqrt 2) * hrel +
        ((q3 : ℝ) ^ 2 * Real.sqrt 3 + (q1 : ℝ) * (q3 : ℝ)) * hsq2
    have hsqrt3 : Real.sqrt 3 = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
      have hd' : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd
      simp only [a, b]
      push_cast at hmul ⊢
      field_simp
      linarith
    have hsq3 : ((a ^ 2 + 2 * b ^ 2 - 3 : ℚ) : ℝ) + ((2 * a * b : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
      have h3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
      linear_combination -((a : ℝ) + (b : ℝ) * Real.sqrt 2 + Real.sqrt 3) * hsqrt3 -
        (b : ℝ) ^ 2 * h2 + h3
    rcases rat_add_sqrt2_eq_zero hsq3 with ⟨hsum, hprod⟩
    have hab : a = 0 ∨ b = 0 := by
      rcases mul_eq_zero.mp hprod with h2a | hb
      · left
        rcases mul_eq_zero.mp h2a with h2 | ha
        · norm_num at h2
        · exact ha
      · right
        exact hb
    rcases hab with ha | hb
    · rw [ha] at hsum
      have h6 : (2 * b) ^ 2 = (6 : ℚ) := by linarith
      exact rat_sq_ne_of_irrational_sqrt (by simpa using irrational_sqrt_six) (2 * b) h6
    · rw [hb] at hsum
      have h3 : a ^ 2 = (3 : ℚ) := by linarith
      exact rat_sq_ne_of_irrational_sqrt (by simpa using irrational_sqrt_three) a h3

private def pell2 : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
    let p := pell2 k
    (p.1 + 2 * p.2, p.1 + p.2)

private def pell3 : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 =>
    let p := pell3 m
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

private lemma pell2_pos (k : ℕ) : 1 ≤ (pell2 k).1 ∧ 0 ≤ (pell2 k).2 := by
  induction k with
  | zero => simp [pell2]
  | succ k ih =>
    simp only [pell2]
    omega

private lemma pell2_b_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ (pell2 k).2 := by
  cases k with
  | zero => omega
  | succ k =>
    have := pell2_pos k
    simp only [pell2]
    omega

private lemma pell2_b_strictMono : StrictMono (fun k => (pell2 k).2) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  have := pell2_pos k
  simp only [pell2]
  omega

private lemma pell2_add_sqrt2 (k : ℕ) :
    ((pell2 k).1 : ℝ) + ((pell2 k).2 : ℝ) * Real.sqrt 2 = (1 + Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp [pell2]
  | succ k ih =>
    have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
    simp only [pell2, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    linear_combination (1 + Real.sqrt 2) * ih - ((pell2 k).2 : ℝ) * hsq

private lemma pell2_sub_sqrt2 (k : ℕ) :
    ((pell2 k).1 : ℝ) - ((pell2 k).2 : ℝ) * Real.sqrt 2 = (1 - Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp [pell2]
  | succ k ih =>
    have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
    simp only [pell2, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    linear_combination (1 - Real.sqrt 2) * ih - ((pell2 k).2 : ℝ) * hsq

private lemma pell3_pos (m : ℕ) : 1 ≤ (pell3 m).1 ∧ 0 ≤ (pell3 m).2 := by
  induction m with
  | zero => simp [pell3]
  | succ m ih =>
    simp only [pell3]
    omega

private lemma pell3_a_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (pell3 m).2 := by
  cases m with
  | zero => omega
  | succ m =>
    have := pell3_pos m
    simp only [pell3]
    omega

private lemma pell3_a_strictMono : StrictMono (fun m => (pell3 m).2) := by
  refine strictMono_nat_of_lt_succ (fun m => ?_)
  have := pell3_pos m
  simp only [pell3]
  omega

private lemma pell3_add_sqrt3 (m : ℕ) :
    ((pell3 m).1 : ℝ) + ((pell3 m).2 : ℝ) * Real.sqrt 3 = (2 + Real.sqrt 3) ^ m := by
  induction m with
  | zero => simp [pell3]
  | succ m ih =>
    have hsq : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
    simp only [pell3, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    linear_combination (2 + Real.sqrt 3) * ih - ((pell3 m).2 : ℝ) * hsq

private lemma pell3_sub_sqrt3 (m : ℕ) :
    ((pell3 m).1 : ℝ) - ((pell3 m).2 : ℝ) * Real.sqrt 3 = (2 - Real.sqrt 3) ^ m := by
  induction m with
  | zero => simp [pell3]
  | succ m ih =>
    have hsq : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
    simp only [pell3, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    linear_combination (2 - Real.sqrt 3) * ih - ((pell3 m).2 : ℝ) * hsq

private noncomputable def s1 (k m : ℕ) : ℝ :=
  (1 + Real.sqrt 2) ^ k * (2 - Real.sqrt 3) ^ m

private noncomputable def s2 (k m : ℕ) : ℝ :=
  (1 - Real.sqrt 2) ^ k * (2 + Real.sqrt 3) ^ m

private noncomputable def s3 (k m : ℕ) : ℝ :=
  (1 - Real.sqrt 2) ^ k * (2 - Real.sqrt 3) ^ m

private def nVal (k m : ℕ) : ℤ :=
  (pell2 k).2 * (pell3 m).2

private lemma s1_mul_s2 {k m : ℕ} (hk : Odd k) : s1 k m * s2 k m = -1 := by
  unfold s1 s2
  have h1 : (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 := by
    have := sqrt2_sq
    linarith
  have h2 : (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 1 := by
    have := sqrt3_sq
    linarith
  calc
    (1 + Real.sqrt 2) ^ k * (2 - Real.sqrt 3) ^ m *
        ((1 - Real.sqrt 2) ^ k * (2 + Real.sqrt 3) ^ m)
      = ((1 + Real.sqrt 2) * (1 - Real.sqrt 2)) ^ k *
          ((2 - Real.sqrt 3) * (2 + Real.sqrt 3)) ^ m := by
          rw [mul_pow, mul_pow]
          ring
    _ = (-1) ^ k * 1 ^ m := by rw [h1, h2]
    _ = -1 := by rw [hk.neg_one_pow, one_pow, mul_one]

private lemma s3_bounds {k m : ℕ} (hk : Odd k) (hm : 1 ≤ m) :
    -(12 : ℝ) / 100 < s3 k m ∧ s3 k m < 0 := by
  rcases hk with ⟨j, rfl⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h2 := sqrt2_bounds
  have h3 := sqrt3_bounds
  have ha_neg : 1 - Real.sqrt 2 < 0 := by linarith
  have ha2_pos : 0 < (1 - Real.sqrt 2) ^ 2 := sq_pos_of_neg ha_neg
  have ha2_le : (1 - Real.sqrt 2) ^ 2 ≤ 1 := by nlinarith
  have hj_pos : 0 < ((1 - Real.sqrt 2) ^ 2) ^ j := pow_pos ha2_pos j
  have hj_le : ((1 - Real.sqrt 2) ^ 2) ^ j ≤ 1 := pow_le_one₀ ha2_pos.le ha2_le
  have hk_eq : (1 - Real.sqrt 2) ^ (2 * j + 1) = (1 - Real.sqrt 2) * ((1 - Real.sqrt 2) ^ 2) ^ j := by
    rw [pow_succ, pow_mul]
    ring
  have hk_neg : (1 - Real.sqrt 2) ^ (2 * j + 1) < 0 := by
    rw [hk_eq]
    exact mul_neg_of_neg_of_pos ha_neg hj_pos
  have hk_ge : 1 - Real.sqrt 2 ≤ (1 - Real.sqrt 2) ^ (2 * j + 1) := by
    rw [hk_eq]
    nlinarith
  have hb_pos : 0 < 2 - Real.sqrt 3 := by linarith
  have hb_le : 2 - Real.sqrt 3 ≤ 1 := by linarith
  have hm'_pos : 0 < (2 - Real.sqrt 3) ^ m' := pow_pos hb_pos m'
  have hm'_le : (2 - Real.sqrt 3) ^ m' ≤ 1 := pow_le_one₀ hb_pos.le hb_le
  have hm_pos : 0 < (2 - Real.sqrt 3) ^ (m' + 1) := pow_pos hb_pos (m' + 1)
  have hm_le : (2 - Real.sqrt 3) ^ (m' + 1) ≤ 2 - Real.sqrt 3 := by
    rw [pow_succ]
    nlinarith
  unfold s3
  constructor
  · nlinarith
  · exact mul_neg_of_neg_of_pos hk_neg hm_pos

private lemma eval_polyF_zero_of_bounds {k m : ℕ} (hk : Odd k) (hm : 1 ≤ m)
    (hs1_lo : (45 : ℝ) / 100 < s1 k m) (hs1_hi : s1 k m < 88 / 100) :
    MvPolynomial.eval (orbitPt alphaVec (nVal k m)) polyF = 0 := by
  have hprod : s1 k m * s2 k m = -1 := s1_mul_s2 hk
  have hs3 : -(12 : ℝ) / 100 < s3 k m ∧ s3 k m < 0 := s3_bounds hk hm
  have h2 := sqrt2_bounds
  have h3 := sqrt3_bounds
  have h2_pos : 0 < Real.sqrt 2 := by linarith
  have h3_pos : 0 < Real.sqrt 3 := by linarith
  have hs1_pos : 0 < s1 k m := by linarith
  have hs2_lo : -(100 : ℝ) / 45 < s2 k m := by nlinarith
  have hs2_hi : s2 k m < -(100 : ℝ) / 88 := by nlinarith
  set X : ℝ := (s3 k m - s2 k m) / (2 * Real.sqrt 3)
  set Y : ℝ := (s1 k m - s3 k m) / (2 * Real.sqrt 2)
  set Z : ℝ := -(s1 k m + s2 k m) / 2
  have hp2p := pell2_add_sqrt2 k
  have hp2m := pell2_sub_sqrt2 k
  have hp3p := pell3_add_sqrt3 m
  have hp3m := pell3_sub_sqrt3 m
  have hb1 : 2 * ((pell2 k).2 : ℝ) * Real.sqrt 2 = (1 + Real.sqrt 2) ^ k - (1 - Real.sqrt 2) ^ k := by
    linarith
  have hc1 : 2 * ((pell2 k).1 : ℝ) = (1 + Real.sqrt 2) ^ k + (1 - Real.sqrt 2) ^ k := by
    linarith
  have ha2 : 2 * ((pell3 m).2 : ℝ) * Real.sqrt 3 = (2 + Real.sqrt 3) ^ m - (2 - Real.sqrt 3) ^ m := by
    linarith
  have hc2 : 2 * ((pell3 m).1 : ℝ) = (2 + Real.sqrt 3) ^ m + (2 - Real.sqrt 3) ^ m := by
    linarith
  have hX_eq : ((nVal k m : ℤ) : ℝ) * alphaVec 0 - (((pell2 k).1 * (pell3 m).2 : ℤ) : ℝ) = X := by
    simp only [alphaVec, Matrix.cons_val_zero, nVal, Int.cast_mul]
    have hne : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    calc
      (((pell2 k).2 : ℝ) * ((pell3 m).2 : ℝ) * Real.sqrt 2 -
          ((pell2 k).1 : ℝ) * ((pell3 m).2 : ℝ)) * (2 * Real.sqrt 3)
        = -(((pell2 k).1 : ℝ) - ((pell2 k).2 : ℝ) * Real.sqrt 2) *
            (2 * ((pell3 m).2 : ℝ) * Real.sqrt 3) := by ring
      _ = -((1 - Real.sqrt 2) ^ k) * ((2 + Real.sqrt 3) ^ m - (2 - Real.sqrt 3) ^ m) := by
            rw [hp2m, ha2]
      _ = s3 k m - s2 k m := by unfold s2 s3; ring
  have hY_eq : ((nVal k m : ℤ) : ℝ) * alphaVec 1 - ((-((pell2 k).2 * (pell3 m).1) : ℤ) : ℝ) = Y := by
    simp only [alphaVec, Matrix.cons_val_one, Matrix.head_cons, nVal, Int.cast_neg, Int.cast_mul]
    have hne : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    calc
      (((pell2 k).2 : ℝ) * ((pell3 m).2 : ℝ) * -Real.sqrt 3 -
          -(((pell2 k).2 : ℝ) * ((pell3 m).1 : ℝ))) * (2 * Real.sqrt 2)
        = (2 * ((pell2 k).2 : ℝ) * Real.sqrt 2) *
            (((pell3 m).1 : ℝ) - ((pell3 m).2 : ℝ) * Real.sqrt 3) := by ring
      _ = ((1 + Real.sqrt 2) ^ k - (1 - Real.sqrt 2) ^ k) * (2 - Real.sqrt 3) ^ m := by
            rw [hb1, hp3m]
      _ = s1 k m - s3 k m := by unfold s1 s3; ring
  have hZ_eq : ((nVal k m : ℤ) : ℝ) * alphaVec 2 - (((pell2 k).1 * (pell3 m).1 : ℤ) : ℝ) = Z := by
    simp only [alphaVec, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nVal, Int.cast_mul]
    rw [sqrt6_eq]
    have h4 : 4 * (((pell2 k).2 : ℝ) * ((pell3 m).2 : ℝ) * (Real.sqrt 2 * Real.sqrt 3) -
        ((pell2 k).1 : ℝ) * ((pell3 m).1 : ℝ)) = -2 * (s1 k m + s2 k m) := by
      calc
        4 * (((pell2 k).2 : ℝ) * ((pell3 m).2 : ℝ) * (Real.sqrt 2 * Real.sqrt 3) -
            ((pell2 k).1 : ℝ) * ((pell3 m).1 : ℝ))
          = (2 * ((pell2 k).2 : ℝ) * Real.sqrt 2) * (2 * ((pell3 m).2 : ℝ) * Real.sqrt 3) -
              (2 * ((pell2 k).1 : ℝ)) * (2 * ((pell3 m).1 : ℝ)) := by ring
        _ = ((1 + Real.sqrt 2) ^ k - (1 - Real.sqrt 2) ^ k) *
              ((2 + Real.sqrt 3) ^ m - (2 - Real.sqrt 3) ^ m) -
            ((1 + Real.sqrt 2) ^ k + (1 - Real.sqrt 2) ^ k) *
              ((2 + Real.sqrt 3) ^ m + (2 - Real.sqrt 3) ^ m) := by
              rw [hb1, ha2, hc1, hc2]
        _ = -2 * (s1 k m + s2 k m) := by unfold s1 s2; ring
    dsimp only [Z]
    linarith
  have hX_range : 0 ≤ X ∧ X < 1 := by
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_lt_one (by positivity)]
      linarith
  have hY_range : 0 ≤ Y ∧ Y < 1 := by
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_lt_one (by positivity)]
      linarith
  have hZ_range : 0 ≤ Z ∧ Z < 1 := by
    constructor
    · dsimp only [Z]
      nlinarith
    · dsimp only [Z]
      nlinarith
  have horb0 : orbitPt alphaVec (nVal k m) 0 = X := by
    unfold orbitPt
    rw [Int.fract_eq_iff]
    exact ⟨hX_range.1, hX_range.2, (pell2 k).1 * (pell3 m).2, by linarith⟩
  have horb1 : orbitPt alphaVec (nVal k m) 1 = Y := by
    unfold orbitPt
    rw [Int.fract_eq_iff]
    exact ⟨hY_range.1, hY_range.2, -((pell2 k).2 * (pell3 m).1), by linarith⟩
  have horb2 : orbitPt alphaVec (nVal k m) 2 = Z := by
    unfold orbitPt
    rw [Int.fract_eq_iff]
    exact ⟨hZ_range.1, hZ_range.2, (pell2 k).1 * (pell3 m).1, by linarith⟩
  simp only [polyF, map_add, map_sub, map_pow, map_mul, map_one, MvPolynomial.eval_X,
    MvPolynomial.eval_C, horb0, horb1, horb2]
  have hsum_xy : Real.sqrt 2 * Y + Real.sqrt 3 * X = (s1 k m - s2 k m) / 2 := by
    dsimp only [X, Y]
    have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt h2_pos
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt h3_pos
    field_simp
    ring
  rw [hsum_xy]
  dsimp only [Z]
  linear_combination hprod

private lemma ratioA_bounds :
    (156 : ℝ) / 100 < (1 + Real.sqrt 2) ^ 2 * (2 - Real.sqrt 3) ∧
      (1 + Real.sqrt 2) ^ 2 * (2 - Real.sqrt 3) < 157 / 100 := by
  have h2 := sqrt2_bounds
  have h3 := sqrt3_bounds
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have heq : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by linarith
  rw [heq]
  constructor <;> nlinarith

private lemma ratioC_bounds :
    (65 : ℝ) / 100 < (1 + Real.sqrt 2) ^ 4 * (2 - Real.sqrt 3) ^ 3 ∧
      (1 + Real.sqrt 2) ^ 4 * (2 - Real.sqrt 3) ^ 3 < 66 / 100 := by
  have h2 := sqrt2_bounds
  have h3 := sqrt3_bounds
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := sqrt2_sq
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have h1 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith
  have heq2 : (1 + Real.sqrt 2) ^ 4 = 17 + 12 * Real.sqrt 2 := by
    calc
      (1 + Real.sqrt 2) ^ 4 = ((1 + Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = (3 + 2 * Real.sqrt 2) ^ 2 := by rw [h1]
      _ = 9 + 12 * Real.sqrt 2 + 4 * Real.sqrt 2 ^ 2 := by ring
      _ = 17 + 12 * Real.sqrt 2 := by rw [hsq2]; ring
  have heq3 : (2 - Real.sqrt 3) ^ 3 = 26 - 15 * Real.sqrt 3 := by
    calc
      (2 - Real.sqrt 3) ^ 3 =
          8 - 12 * Real.sqrt 3 + 6 * Real.sqrt 3 ^ 2 - Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 26 - 15 * Real.sqrt 3 := by rw [hsq3]; ring
  rw [heq2, heq3]
  constructor <;> nlinarith

private lemma ratioB_bounds :
    (1 : ℝ) < (1 + Real.sqrt 2) ^ 6 * (2 - Real.sqrt 3) ^ 4 ∧
      (1 + Real.sqrt 2) ^ 6 * (2 - Real.sqrt 3) ^ 4 < 105 / 100 := by
  have hA := ratioA_bounds
  have hC := ratioC_bounds
  have heq : (1 + Real.sqrt 2) ^ 6 * (2 - Real.sqrt 3) ^ 4 =
      ((1 + Real.sqrt 2) ^ 2 * (2 - Real.sqrt 3)) *
        ((1 + Real.sqrt 2) ^ 4 * (2 - Real.sqrt 3) ^ 3) := by
    ring
  rw [heq]
  constructor <;> nlinarith

private noncomputable def seq : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | t + 1 =>
    let p := seq t
    if s1 p.1 p.2 < 56 / 100 then (p.1 + 2, p.2 + 1)
    else if s1 p.1 p.2 < 70 / 100 then (p.1 + 6, p.2 + 4)
    else (p.1 + 4, p.2 + 3)

private lemma s1_add (k m dk dm : ℕ) :
    s1 (k + dk) (m + dm) = s1 k m * ((1 + Real.sqrt 2) ^ dk * (2 - Real.sqrt 3) ^ dm) := by
  unfold s1
  rw [pow_add, pow_add]
  ring

private lemma seq_props (t : ℕ) :
    Odd (seq t).1 ∧ 1 ≤ (seq t).2 ∧
      (45 : ℝ) / 100 < s1 (seq t).1 (seq t).2 ∧ s1 (seq t).1 (seq t).2 < 88 / 100 := by
  induction t with
  | zero =>
    have h2 := sqrt2_bounds
    have h3 := sqrt3_bounds
    refine ⟨odd_one, le_rfl, ?_, ?_⟩
    · simp only [seq, s1, pow_one]
      nlinarith
    · simp only [seq, s1, pow_one]
      nlinarith
  | succ t ih =>
    rcases ih with ⟨hodd, hm, hlo, hhi⟩
    have hA := ratioA_bounds
    have hB := ratioB_bounds
    have hC := ratioC_bounds
    simp only [seq]
    split_ifs with h1 h2
    · refine ⟨?_, by omega, ?_, ?_⟩
      · rcases hodd with ⟨j, hj⟩
        exact ⟨j + 1, by omega⟩
      · rw [s1_add, pow_one]
        nlinarith
      · rw [s1_add, pow_one]
        nlinarith
    · refine ⟨?_, by omega, ?_, ?_⟩
      · rcases hodd with ⟨j, hj⟩
        exact ⟨j + 3, by omega⟩
      · rw [s1_add]
        nlinarith
      · rw [s1_add]
        nlinarith
    · refine ⟨?_, by omega, ?_, ?_⟩
      · rcases hodd with ⟨j, hj⟩
        exact ⟨j + 2, by omega⟩
      · rw [s1_add]
        nlinarith
      · rw [s1_add]
        nlinarith

private lemma seq_fst_strictMono : StrictMono (fun t => (seq t).1) := by
  refine strictMono_nat_of_lt_succ (fun t => ?_)
  simp only [seq]
  split_ifs <;> omega

private lemma seq_snd_strictMono : StrictMono (fun t => (seq t).2) := by
  refine strictMono_nat_of_lt_succ (fun t => ?_)
  simp only [seq]
  split_ifs <;> omega

private lemma nSeq_strictMono : StrictMono (fun t => nVal (seq t).1 (seq t).2) := by
  intro t1 t2 ht
  unfold nVal
  have hk : (seq t1).1 < (seq t2).1 := seq_fst_strictMono ht
  have hm : (seq t1).2 < (seq t2).2 := seq_snd_strictMono ht
  have hb : (pell2 (seq t1).1).2 < (pell2 (seq t2).1).2 := pell2_b_strictMono hk
  have ha : (pell3 (seq t1).2).2 < (pell3 (seq t2).2).2 := pell3_a_strictMono hm
  have h1 := seq_props t1
  have hb_pos : 1 ≤ (pell2 (seq t1).1).2 := by
    have hk1 : 1 ≤ (seq t1).1 := by
      rcases h1.1 with ⟨j, hj⟩
      omega
    exact pell2_b_pos hk1
  have ha_pos : 1 ≤ (pell3 (seq t1).2).2 := pell3_a_pos h1.2.1
  nlinarith

end OMA.Mo320579B

theorem OMA.solution : type_of% @OMA.S_mo_320579.main := by
  refine ⟨3, OMA.Mo320579B.alphaVec, OMA.Mo320579B.linearIndependent_alpha,
    OMA.Mo320579B.polyF, OMA.Mo320579B.polyF_ne_zero, ?_⟩
  refine Set.infinite_of_injective_forall_mem OMA.Mo320579B.nSeq_strictMono.injective (fun t => ?_)
  have hp := OMA.Mo320579B.seq_props t
  exact OMA.Mo320579B.eval_polyF_zero_of_bounds hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
