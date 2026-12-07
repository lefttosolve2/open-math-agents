import OMAStatements.S_oeis_a026710

/-!
Proof. Paths in the graph correspond to walks on `ℤ` in the difference `d = i - j` with steps
`±1` (weight `X`) and a loop of weight `X^2` at `d ∈ {-1, 0, 1}`. With `c = X (1 + c^2)`,
`U = (1 - X^2 - X c)⁻¹` and `W = (1 - X^2 - 2 X^2 U)⁻¹`, the series `G d = W` (`d = 0`) and
`G d = X W U c^(|d|-1)` (`d ≠ 0`) satisfy the path recurrence, so `P i j = [X^(i+j)] G (i - j)`.
Summing a row (using parity and `X^|d| ∣ G d`) gives `a (n+1) = [X^n] F`,
`F = W + 2 X W U (1 - c)⁻¹`. Mathar's recurrence is the first-order differential equation
`Σ_j X^j (p_j θ + r_j) F = B` with a polynomial `B` of degree 8, `θ = X d/dX`; it is checked by
an explicit `linear_combination` certificate in the relations defining `c, U, W, (1-c)⁻¹` and
`(1 - 2 X c)⁻¹`.
-/

namespace OMA.S_oeis_a026710

open PowerSeries Finset

/-- Coefficients of `c = X (1 + c^2)` (the shifted Catalan series). -/
noncomputable def ccf : ℕ → ℚ
  | 0 => 0
  | n + 1 => (if n = 0 then 1 else 0) + ∑ i : Fin (n + 1), ccf i * ccf (n - i)
decreasing_by all_goals omega

noncomputable def cs : PowerSeries ℚ := PowerSeries.mk ccf

theorem cs0 : constantCoeff cs = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, cs, coeff_mk, ccf]

theorem hcs : cs = X * (1 + cs ^ 2) := by
  ext m
  rcases m with _ | m
  · simp [cs0]
  · have hh : coeff m (cs ^ 2) = ∑ i ∈ range (m + 1), ccf i * ccf (m - i) := by
      rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [cs]
    rw [coeff_succ_X_mul, map_add, hh, coeff_one]
    rw [cs, coeff_mk, ccf, ← Fin.sum_univ_eq_sum_range (fun i => ccf i * ccf (m - i))]

noncomputable def Us : PowerSeries ℚ := (1 - X ^ 2 - X * cs)⁻¹

theorem hUs : Us * (1 - X ^ 2 - X * cs) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

theorem Us0 : constantCoeff Us = 1 := by
  have := congrArg constantCoeff hUs
  simpa using this

noncomputable def Ws : PowerSeries ℚ := (1 - X ^ 2 - 2 * X ^ 2 * Us)⁻¹

theorem hWs : Ws * (1 - X ^ 2 - 2 * X ^ 2 * Us) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

theorem Ws0 : constantCoeff Ws = 1 := by
  have := congrArg constantCoeff hWs
  simpa using this

noncomputable def Vs : PowerSeries ℚ := (1 - cs)⁻¹

theorem hVs : Vs * (1 - cs) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [cs0])

/-- Generating function of walks from `0` to `±k`. -/
noncomputable def Gn : ℕ → PowerSeries ℚ
  | 0 => Ws
  | k + 1 => X * Ws * Us * cs ^ k

noncomputable def G (d : ℤ) : PowerSeries ℚ := Gn d.natAbs

theorem ser (d : ℤ) : G d = X * (G (d - 1) + G (d + 1)) +
    (if d.natAbs ≤ 1 then X ^ 2 * G d else 0) + (if d = 0 then 1 else 0) := by
  unfold G
  rcases lt_trichotomy d 0 with hd | hd | hd
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, d = -((m : ℤ) + 1) := ⟨(-d).toNat - 1, by omega⟩
    subst hm
    have e1 : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
    have e2 : (-((m : ℤ) + 1) - 1).natAbs = m + 2 := by omega
    have e3 : (-((m : ℤ) + 1) + 1).natAbs = m := by omega
    rw [e1, e2, e3]
    rcases m with _ | m
    · rw [if_pos (by omega), if_neg (by omega)]
      simp only [Gn]
      linear_combination (X * Ws : PowerSeries ℚ) * hUs
    · rw [if_neg (by omega), if_neg (by omega)]
      simp only [Gn]
      linear_combination (X * Ws * Us * cs ^ m) * hcs
  · subst hd
    simp only [Int.natAbs_zero, zero_sub, zero_add, if_true, Gn]
    have e : (-1 : ℤ).natAbs = 1 := rfl
    rw [e, Int.natAbs_one]
    simp only [Gn, pow_zero, mul_one, zero_le_one, if_true]
    linear_combination hWs
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, d = (m : ℤ) + 1 := ⟨d.toNat - 1, by omega⟩
    subst hm
    have e1 : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    have e2 : ((m : ℤ) + 1 - 1).natAbs = m := by omega
    have e3 : ((m : ℤ) + 1 + 1).natAbs = m + 2 := by omega
    rw [e1, e2, e3]
    rcases m with _ | m
    · rw [if_pos (by omega), if_neg (by omega)]
      simp only [Gn]
      linear_combination (X * Ws : PowerSeries ℚ) * hUs
    · rw [if_neg (by omega), if_neg (by omega)]
      simp only [Gn]
      linear_combination (X * Ws * Us * cs ^ m) * hcs

theorem cr (m : ℕ) (d : ℤ) : coeff (m + 1) (G d) =
    coeff m (G (d - 1)) + coeff m (G (d + 1)) +
      (if d.natAbs ≤ 1 ∧ 1 ≤ m then coeff (m - 1) (G d) else 0) := by
  conv_lhs => rw [ser d]
  rw [map_add, map_add, coeff_succ_X_mul, map_add]
  have h1 : coeff (m + 1) (if d = 0 then (1 : PowerSeries ℚ) else 0) = 0 := by
    split_ifs <;> simp [coeff_one]
  rw [h1, add_zero]
  congr 1
  split_ifs with h2 h3 h3
  · rw [coeff_X_pow_mul', if_pos (by omega)]; congr 1
  · rw [coeff_X_pow_mul', if_neg (by omega)]
  · omega
  · simp

theorem Gn_dvd (k : ℕ) : X ^ k ∣ Gn k := by
  rcases k with _ | k
  · simp
  · obtain ⟨g, hg⟩ : X ∣ cs := X_dvd_iff.mpr cs0
    refine ⟨Ws * Us * g ^ k, ?_⟩
    simp only [Gn, hg]; ring

theorem vanish (m k : ℕ) (h : m < k) : coeff m (Gn k) = 0 := by
  obtain ⟨g, hg⟩ := Gn_dvd k
  rw [hg, coeff_X_pow_mul', if_neg (by omega)]

theorem c0 (d : ℤ) : coeff 0 (G d) = if d = 0 then 1 else 0 := by
  unfold G
  split_ifs with hd
  · subst hd; simp [Gn, Ws0]
  · exact vanish 0 _ (by omega)

theorem par : ∀ m : ℕ, ∀ d : ℤ, (m + d.natAbs) % 2 = 1 → coeff m (G d) = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro d hd
    rcases m with _ | m
    · rw [c0, if_neg (by omega)]
    · rw [cr m d, ih m (by omega) (d - 1) (by omega), ih m (by omega) (d + 1) (by omega)]
      split_ifs with h
      · rw [ih (m - 1) (by omega) d (by omega)]; simp
      · simp

theorem diag (k : ℕ) : coeff k (Gn k) = 1 := by
  induction k with
  | zero => simp [Gn, Ws0]
  | succ k ih =>
    have := cr k ((k : ℤ) + 1)
    unfold G at this
    have e1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    have e2 : ((k : ℤ) + 1 - 1).natAbs = k := by omega
    have e3 : ((k : ℤ) + 1 + 1).natAbs = k + 2 := by omega
    rw [e1, e2, e3, ih, vanish k (k + 2) (by omega), if_neg (by omega)] at this
    simpa using this

theorem PC : ∀ i j : ℕ, (P i j : ℚ) = coeff (i + j) (G ((i : ℤ) - j)) := by
  intro i
  induction i with
  | zero =>
    intro j
    unfold G
    rw [show ((0 : ℕ) : ℤ) - j = -(j : ℤ) by simp, Int.natAbs_neg, Int.natAbs_natCast, zero_add,
      diag]
    simp [P]
  | succ i ih =>
    intro j
    induction j with
    | zero =>
      unfold G
      rw [show ((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) by simp,
        Int.natAbs_natCast, add_zero, diag]
      simp [P]
    | succ j ihj =>
      rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by ring, cr]
      have A1 : ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) - 1 = (i : ℤ) - ((j + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have A2 : ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) - (j : ℤ) := by
        push_cast; ring
      have A3 : ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) := by
        push_cast; ring
      rw [A1, A2, A3, P, Nat.cast_add, Nat.cast_add, ih (j + 1), ihj,
        show i + (j + 1) = i + j + 1 by ring, show i + 1 + j = i + j + 1 by ring]
      congr 1
      by_cases hc : i ≤ j + 1 ∧ j ≤ i + 1
      · rw [if_pos hc, if_pos ⟨by omega, by omega⟩, ih j, show i + j + 1 - 1 = i + j by omega]
      · rw [if_neg hc, if_neg (by omega)]; simp

noncomputable def F : PowerSeries ℚ := Ws + 2 * (X : PowerSeries ℚ) * Ws * Us * Vs


noncomputable def F1 : PowerSeries ℚ := X * d⁄dX ℚ F

lemma dnum (n : ℕ) [n.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ n

theorem cX (G : PowerSeries ℚ) (m : ℕ) : coeff m (X * d⁄dX ℚ G) = m * coeff m G := by
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cF1 (m : ℕ) : coeff m F1 = m * coeff m F := cX F m

set_option maxHeartbeats 4000000 in
theorem key : ((X : PowerSeries ℚ) ^ 0 * ((-2) * F1 + 2 * F) + (X : PowerSeries ℚ) ^ 1 * ((-2) * F1 + 8 * F) + (X : PowerSeries ℚ) ^ 2 * (21 * F1 + 1 * F) + (X : PowerSeries ℚ) ^ 3 * (19 * F1 + (-42) * F) + (X : PowerSeries ℚ) ^ 4 * ((-69) * F1 + (-49) * F) + (X : PowerSeries ℚ) ^ 5 * ((-50) * F1 + 22 * F) + (X : PowerSeries ℚ) ^ 6 * (75 * F1 + 51 * F) + (X : PowerSeries ℚ) ^ 7 * (25 * F1 + 38 * F) + (X : PowerSeries ℚ) ^ 8 * ((-29) * F1 + (-49) * F) + (X : PowerSeries ℚ) ^ 9 * ((-4) * F1 + (-14) * F) + (X : PowerSeries ℚ) ^ 10 * (4 * F1 + 12 * F)) - (-4 * (X : PowerSeries ℚ) ^ 8 + 6 * (X : PowerSeries ℚ) ^ 7 - 3 * (X : PowerSeries ℚ) ^ 6 + 22 * (X : PowerSeries ℚ) ^ 5 - 18 * (X : PowerSeries ℚ) ^ 4 - 26 * (X : PowerSeries ℚ) ^ 3 + 3 * (X : PowerSeries ℚ) ^ 2 + 8 * (X : PowerSeries ℚ) + 2) = 0 := by
  set dU : ℚ⟦X⟧ := 1 - X ^ 2 - X * cs
  set dV : ℚ⟦X⟧ := 1 - cs
  set dK : ℚ⟦X⟧ := 1 - 2 * X * cs
  set DW : ℚ⟦X⟧ := dU * (1 - X ^ 2) - 2 * X ^ 2
  set denF : ℚ⟦X⟧ := DW * dV
  set numF : ℚ⟦X⟧ := dU * dV + 2 * X
  have hWD : Ws * DW = dU := by dsimp [DW, dU]; linear_combination dU * hWs + 2 * X ^ 2 * Ws * hUs
  have hF : F * denF = numF := by
    dsimp [F, denF, numF, dU, dV, DW]
    dsimp [DW, dU] at hWD
    linear_combination (1 - cs) * hWD + 2 * X * Ws * Us * ((1 - X ^ 2 - X * cs) * (1 - X ^ 2) - 2 * X ^ 2) * hVs + 2 * X * (Us * hWD + hUs)
  have hdc : d⁄dX ℚ cs * dK = 1 + cs ^ 2 := by
    have e := congrArg (d⁄dX ℚ) hcs
    simp [Derivation.leibniz, Derivation.leibniz_pow] at e
    dsimp [dK]; linear_combination e
  have hdnumF : d⁄dX ℚ numF * dK = (1 - 3*X + X^2) + (-1 + 4*X^2)*cs + (X - 3*X^2)*cs^2 := by
    have e : d⁄dX ℚ numF = d⁄dX ℚ ((1 - X ^ 2 - X * cs) * (1 - cs) + 2 * X) := rfl
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 2] at e
    rw [e]; dsimp [dK]; linear_combination ((-1 - X + X^2) + (2*X)*cs) * hdc
  have hddenF : d⁄dX ℚ denF * dK = (-1 - 9*X + 4*X^2 + 5*X^3 - X^4) + (-1 + 10*X + 19*X^2 - 6*X^3 - 8*X^4)*cs + (X - 15*X^2 - 5*X^3 + 7*X^4)*cs^2 + (4*X^3)*cs^3 := by
    have e : d⁄dX ℚ denF = d⁄dX ℚ (((1 - X ^ 2 - X * cs) * (1 - X ^ 2) - 2 * X ^ 2) * (1 - cs)) := rfl
    simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 2] at e
    rw [e]; dsimp [dK]; linear_combination ((-1 - X + 4*X^2 + X^3 - X^4) + (2*X - 2*X^3)*cs) * hdc
  have hdF : d⁄dX ℚ F * denF + F * d⁄dX ℚ denF = d⁄dX ℚ numF := by
    have e := congrArg (d⁄dX ℚ) hF; simp [Derivation.leibniz] at e; linear_combination e
  have hF1 : F1 * (denF ^ 2 * dK) = X * (((1 - 3*X + X^2) + (-1 + 4*X^2)*cs + (X - 3*X^2)*cs^2) * denF - numF * ((-1 - 9*X + 4*X^2 + 5*X^3 - X^4) + (-1 + 10*X + 19*X^2 - 6*X^3 - 8*X^4)*cs + (X - 15*X^2 - 5*X^3 + 7*X^4)*cs^2 + (4*X^3)*cs^3)) := by
    dsimp [F1]
    linear_combination X * denF * dK * hdF - X * d⁄dX ℚ denF * dK * hF + X * denF * hdnumF - X * numF * hddenF
  have hA : (-2 - 2 * X + 21 * X ^ 2 + 19 * X ^ 3 - 69 * X ^ 4 - 50 * X ^ 5 + 75 * X ^ 6 + 25 * X ^ 7 - 29 * X ^ 8 - 4 * X ^ 9 + 4 * X ^ 10) * (F1 * (denF ^ 2 * dK)) +
      (2 + 8 * X + X ^ 2 - 42 * X ^ 3 - 49 * X ^ 4 + 22 * X ^ 5 + 51 * X ^ 6 + 38 * X ^ 7 - 49 * X ^ 8 - 14 * X ^ 9 + 12 * X ^ 10) * (F * denF) * (denF * dK) -
      (-4 * X ^ 8 + 6 * X ^ 7 - 3 * X ^ 6 + 22 * X ^ 5 - 18 * X ^ 4 - 26 * X ^ 3 + 3 * X ^ 2 + 8 * X + 2) * (denF ^ 2 * dK) = 0 := by
    rw [hF1, hF]; dsimp [denF, DW, dU, dV, dK, numF]
    linear_combination ((-20*X^3 - 56*X^4 + 148*X^5 + 398*X^6 - 364*X^7 - 800*X^8 + 468*X^9 + 514*X^10 - 280*X^11 - 136*X^12 + 72*X^13 + 16*X^14 - 8*X^15) + (-8*X^2 - 12*X^3 + 124*X^4 + 216*X^5 - 556*X^6 - 1020*X^7 + 752*X^8 + 1240*X^9 - 584*X^10 - 432*X^11 + 196*X^12 + 40*X^13 - 20*X^14)*cs + (16*X^3 + 32*X^4 - 140*X^5 - 174*X^6 + 584*X^7 + 440*X^8 - 780*X^9 - 178*X^10 + 304*X^11 - 24*X^12 - 16*X^13)*cs^2 + (-8*X^4 - 24*X^5 + 28*X^6 + 40*X^7 - 148*X^8 - 40*X^9 + 132*X^10 - 24*X^11 - 4*X^12)*cs^3) * hcs
  have hmul : (denF ^ 2 * dK) * (((X : PowerSeries ℚ) ^ 0 * ((-2) * F1 + 2 * F) + (X : PowerSeries ℚ) ^ 1 * ((-2) * F1 + 8 * F) + (X : PowerSeries ℚ) ^ 2 * (21 * F1 + 1 * F) + (X : PowerSeries ℚ) ^ 3 * (19 * F1 + (-42) * F) + (X : PowerSeries ℚ) ^ 4 * ((-69) * F1 + (-49) * F) + (X : PowerSeries ℚ) ^ 5 * ((-50) * F1 + 22 * F) + (X : PowerSeries ℚ) ^ 6 * (75 * F1 + 51 * F) + (X : PowerSeries ℚ) ^ 7 * (25 * F1 + 38 * F) + (X : PowerSeries ℚ) ^ 8 * ((-29) * F1 + (-49) * F) + (X : PowerSeries ℚ) ^ 9 * ((-4) * F1 + (-14) * F) + (X : PowerSeries ℚ) ^ 10 * (4 * F1 + 12 * F)) - (-4 * (X : PowerSeries ℚ) ^ 8 + 6 * (X : PowerSeries ℚ) ^ 7 - 3 * (X : PowerSeries ℚ) ^ 6 + 22 * (X : PowerSeries ℚ) ^ 5 - 18 * (X : PowerSeries ℚ) ^ 4 - 26 * (X : PowerSeries ℚ) ^ 3 + 3 * (X : PowerSeries ℚ) ^ 2 + 8 * (X : PowerSeries ℚ) + 2)) = 0 := by
    linear_combination hA
  have hne : denF ^ 2 * dK ≠ 0 := fun h => by
    have := congrArg constantCoeff h; simp [denF, DW, dU, dV, dK, cs0, map_ofNat] at this
  exact (mul_eq_zero.1 hmul).resolve_left hne

theorem keyC : ((X : PowerSeries ℚ) ^ 0 * (C (-2 : ℚ) * F1 + C (2 : ℚ) * F) + (X : PowerSeries ℚ) ^ 1 * (C (-2 : ℚ) * F1 + C (8 : ℚ) * F) + (X : PowerSeries ℚ) ^ 2 * (C (21 : ℚ) * F1 + C (1 : ℚ) * F) + (X : PowerSeries ℚ) ^ 3 * (C (19 : ℚ) * F1 + C (-42 : ℚ) * F) + (X : PowerSeries ℚ) ^ 4 * (C (-69 : ℚ) * F1 + C (-49 : ℚ) * F) + (X : PowerSeries ℚ) ^ 5 * (C (-50 : ℚ) * F1 + C (22 : ℚ) * F) + (X : PowerSeries ℚ) ^ 6 * (C (75 : ℚ) * F1 + C (51 : ℚ) * F) + (X : PowerSeries ℚ) ^ 7 * (C (25 : ℚ) * F1 + C (38 : ℚ) * F) + (X : PowerSeries ℚ) ^ 8 * (C (-29 : ℚ) * F1 + C (-49 : ℚ) * F) + (X : PowerSeries ℚ) ^ 9 * (C (-4 : ℚ) * F1 + C (-14 : ℚ) * F) + (X : PowerSeries ℚ) ^ 10 * (C (4 : ℚ) * F1 + C (12 : ℚ) * F)) - (C (2 : ℚ) * (X : PowerSeries ℚ) ^ 0 + C (8 : ℚ) * (X : PowerSeries ℚ) ^ 1 + C (3 : ℚ) * (X : PowerSeries ℚ) ^ 2 + C (-26 : ℚ) * (X : PowerSeries ℚ) ^ 3 + C (-18 : ℚ) * (X : PowerSeries ℚ) ^ 4 + C (22 : ℚ) * (X : PowerSeries ℚ) ^ 5 + C (-3 : ℚ) * (X : PowerSeries ℚ) ^ 6 + C (6 : ℚ) * (X : PowerSeries ℚ) ^ 7 + C (-4 : ℚ) * (X : PowerSeries ℚ) ^ 8) = 0 := by
  simp only [map_neg, map_ofNat, map_one]
  linear_combination key

/-! Row sums. -/

theorem sum_double (g : ℕ → ℚ) (p : ℕ) :
    ∑ t ∈ range (2 * p), g t = ∑ s ∈ range p, (g (2 * s) + g (2 * s + 1)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

theorem rowsum (n : ℕ) (f : ℕ → ℚ) (hf : ∀ d, (n + d) % 2 = 1 → f d = 0) :
    ∑ k ∈ range (n + 1), f (((n - k : ℕ) : ℤ) - k).natAbs = f 0 + 2 * ∑ t ∈ range n, f (t + 1) := by
  rcases Nat.even_or_odd' n with ⟨p, rfl | rfl⟩
  · rw [show 2 * p + 1 = p + (p + 1) by ring, sum_range_add]
    have S1 : ∑ k ∈ range p, f (((2 * p - k : ℕ) : ℤ) - ((k : ℕ) : ℤ)).natAbs
        = ∑ s ∈ range p, f (2 * s + 1 + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      congr 1; omega
    have S2 : ∑ x ∈ range (p + 1), f (((2 * p - (p + x) : ℕ) : ℤ) - ((p + x : ℕ) : ℤ)).natAbs
        = f 0 + ∑ s ∈ range p, f (2 * s + 1 + 1) := by
      rw [sum_range_succ', add_comm]
      congr 1
      · congr 1; omega
      · refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        congr 1; omega
    have S3 : ∑ s ∈ range p, (f (2 * s + 1) + f (2 * s + 1 + 1)) =
        ∑ s ∈ range p, f (2 * s + 1 + 1) := by
      refine sum_congr rfl fun s hs => ?_
      rw [hf (2 * s + 1) (by omega), zero_add]
    rw [S1, S2, sum_double (fun t => f (t + 1)) p, S3]
    ring
  · rw [show 2 * p + 1 + 1 = (p + 1) + (p + 1) by ring, sum_range_add]
    have S1 : ∑ k ∈ range (p + 1), f (((2 * p + 1 - k : ℕ) : ℤ) - ((k : ℕ) : ℤ)).natAbs
        = ∑ s ∈ range (p + 1), f (2 * s + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      congr 1; omega
    have S2 : ∑ x ∈ range (p + 1), f (((2 * p + 1 - (p + 1 + x) : ℕ) : ℤ) -
        ((p + 1 + x : ℕ) : ℤ)).natAbs = ∑ s ∈ range (p + 1), f (2 * s + 1) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      congr 1; omega
    have S3 : ∑ s ∈ range p, (f (2 * s + 1) + f (2 * s + 1 + 1)) = ∑ s ∈ range p, f (2 * s + 1) := by
      refine sum_congr rfl fun s hs => ?_
      rw [hf (2 * s + 1 + 1) (by omega), add_zero]
    rw [S1, S2, hf 0 (by omega), sum_range_succ (fun t => f (t + 1)) (2 * p),
      sum_double (fun t => f (t + 1)) p, S3, sum_range_succ (fun s => f (2 * s + 1)) p]
    ring

theorem coeffF (n : ℕ) : coeff n F =
    coeff n (Gn 0) + 2 * ∑ t ∈ range n, coeff n (Gn (t + 1)) := by
  have geo : Vs = (∑ t ∈ range n, cs ^ t) + cs ^ n * Vs := by
    have g := geom_sum_mul_neg cs n
    linear_combination (∑ t ∈ range n, cs ^ t) * hVs - Vs * g
  have hsplit : F = Gn 0 + C (2 : ℚ) * (∑ t ∈ range n, Gn (t + 1)) +
      C (2 : ℚ) * (X ^ (n + 1) * (Ws * Us * Vs * (1 + cs ^ 2) ^ n)) := by
    have hp : cs ^ n = X ^ n * (1 + cs ^ 2) ^ n := by rw [← mul_pow, ← hcs]
    simp only [Gn, map_ofNat]
    rw [← Finset.mul_sum, F]
    conv_lhs => rw [geo]
    rw [hp]
    ring
  rw [hsplit, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega),
    map_sum]
  ring

theorem aF (n : ℕ) : (a (n + 1) : ℚ) = coeff n F := by
  rw [coeffF, a, Nat.cast_sum]
  have E : ∀ k ∈ range (n + 1), ((P (n + 1 - 1 - k) k : ℕ) : ℚ) =
      coeff n (Gn (((n - k : ℕ) : ℤ) - k).natAbs) := by
    intro k hk
    have := mem_range.mp hk
    rw [show n + 1 - 1 - k = n - k by omega, PC, show n - k + k = n by omega]
    rfl
  rw [sum_congr rfl E]
  apply rowsum n (fun d => coeff n (Gn d))
  intro d hd
  have := par n (d : ℤ) (by simpa using hd)
  simpa [G] using this

theorem solution_main : ∀ n : ℕ, 11 ≤ n →
    2 * (-(n : ℤ) + 2) * (a n : ℤ) + 2 * (-(n : ℤ) + 6) * (a (n - 1) : ℤ)
      + (21 * (n : ℤ) - 62) * (a (n - 2) : ℤ) + (19 * (n : ℤ) - 118) * (a (n - 3) : ℤ)
      + (-69 * (n : ℤ) + 296) * (a (n - 4) : ℤ) + 2 * (-25 * (n : ℤ) + 161) * (a (n - 5) : ℤ)
      + 3 * (25 * (n : ℤ) - 158) * (a (n - 6) : ℤ) + (25 * (n : ℤ) - 162) * (a (n - 7) : ℤ)
      + (-29 * (n : ℤ) + 212) * (a (n - 8) : ℤ) + 2 * (-2 * (n : ℤ) + 13) * (a (n - 9) : ℤ)
      + 4 * ((n : ℤ) - 8) * (a (n - 10) : ℤ) = 0 := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 11 := ⟨n - 11, by omega⟩
  have K := congrArg (coeff (q + 10)) keyC
  simp only [map_add, map_sub, map_zero, coeff_X_pow_mul', mul_add, coeff_C_mul] at K
  simp only [show 0 ≤ q + 10 by omega, show 1 ≤ q + 10 by omega, show 2 ≤ q + 10 by omega,
    show 3 ≤ q + 10 by omega, show 4 ≤ q + 10 by omega, show 5 ≤ q + 10 by omega,
    show 6 ≤ q + 10 by omega, show 7 ≤ q + 10 by omega, show 8 ≤ q + 10 by omega,
    show 9 ≤ q + 10 by omega, show 10 ≤ q + 10 by omega, if_true, cF1] at K
  simp only [coeff_X_pow, show q + 10 ≠ 0 by omega, show q + 10 ≠ 1 by omega,
    show q + 10 ≠ 2 by omega, show q + 10 ≠ 3 by omega, show q + 10 ≠ 4 by omega,
    show q + 10 ≠ 5 by omega, show q + 10 ≠ 6 by omega, show q + 10 ≠ 7 by omega,
    show q + 10 ≠ 8 by omega, if_false] at K
  simp only [show q + 10 - 0 = q + 10 by omega, show q + 10 - 1 = q + 9 by omega,
    show q + 10 - 2 = q + 8 by omega, show q + 10 - 3 = q + 7 by omega,
    show q + 10 - 4 = q + 6 by omega, show q + 10 - 5 = q + 5 by omega,
    show q + 10 - 6 = q + 4 by omega, show q + 10 - 7 = q + 3 by omega,
    show q + 10 - 8 = q + 2 by omega, show q + 10 - 9 = q + 1 by omega,
    show q + 10 - 10 = q by omega, ← aF] at K
  simp only [show q + 11 - 1 = q + 10 by omega, show q + 11 - 2 = q + 9 by omega,
    show q + 11 - 3 = q + 8 by omega, show q + 11 - 4 = q + 7 by omega,
    show q + 11 - 5 = q + 6 by omega, show q + 11 - 6 = q + 5 by omega,
    show q + 11 - 7 = q + 4 by omega, show q + 11 - 8 = q + 3 by omega,
    show q + 11 - 9 = q + 2 by omega, show q + 11 - 10 = q + 1 by omega]
  have K' : ((2 * (-((q + 11 : ℕ) : ℤ) + 2) * (a (q + 11) : ℤ) + 2 * (-((q + 11 : ℕ) : ℤ) + 6) * (a (q + 10) : ℤ)
      + (21 * ((q + 11 : ℕ) : ℤ) - 62) * (a (q + 9) : ℤ) + (19 * ((q + 11 : ℕ) : ℤ) - 118) * (a (q + 8) : ℤ)
      + (-69 * ((q + 11 : ℕ) : ℤ) + 296) * (a (q + 7) : ℤ) + 2 * (-25 * ((q + 11 : ℕ) : ℤ) + 161) * (a (q + 6) : ℤ)
      + 3 * (25 * ((q + 11 : ℕ) : ℤ) - 158) * (a (q + 5) : ℤ) + (25 * ((q + 11 : ℕ) : ℤ) - 162) * (a (q + 4) : ℤ)
      + (-29 * ((q + 11 : ℕ) : ℤ) + 212) * (a (q + 3) : ℤ) + 2 * (-2 * ((q + 11 : ℕ) : ℤ) + 13) * (a (q + 2) : ℤ)
      + 4 * (((q + 11 : ℕ) : ℤ) - 8) * (a (q + 1) : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast at K ⊢
    linear_combination K
  exact_mod_cast K'

end OMA.S_oeis_a026710

theorem OMA.solution : type_of% @OMA.S_oeis_a026710.main := OMA.S_oeis_a026710.solution_main
