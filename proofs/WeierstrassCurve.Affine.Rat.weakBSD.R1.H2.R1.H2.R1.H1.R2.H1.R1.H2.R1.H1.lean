import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1`:
For any Weierstrass curve `E` over `ℚ` and any prime `p`, the geometric `p`-torsion
`{P : E.galoisRepresentation // p • P = 0}` is finite.
We prove by induction on `n ≥ 1` that multiplication by `n` on `W = E.baseChange (AlgebraicClosure ℚ)`
is given on a nonempty Zariski-open set (`D.eval x ≠ 0 ∧ E.eval x ≠ 0`, with `D ≠ 0, E ≠ 0`) by
rational functions in `(x, u)` where `u = 2y + a₁x + a₃`, with leading asymptotic behavior
`x(nP) ~ (1/n²) x` and `u(nP) ~ (1/n³) u`. Every nonzero `p`-torsion point must therefore have
`x`-coordinate in the finite root set of `D * E`, and each `x` admits at most two `y`-coordinates.
-/

open Polynomial WeierstrassCurve
open scoped Classical

namespace OMA.WeakBSDFiniteTorsion

abbrev K := AlgebraicClosure ℚ

private lemma deg_le_add {P Q : K[X]} {d : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (P + Q).natDegree ≤ d :=
  (natDegree_add_le P Q).trans (max_le hP hQ)

private lemma deg_le_sub {P Q : K[X]} {d : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (P - Q).natDegree ≤ d :=
  (natDegree_sub_le P Q).trans (max_le hP hQ)

private lemma deg_le_mul {P Q : K[X]} {d₁ d₂ : ℕ} (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    (P * Q).natDegree ≤ d₁ + d₂ :=
  natDegree_mul_le.trans (add_le_add hP hQ)

private lemma deg_le_sq {P : K[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    (P ^ 2).natDegree ≤ 2 * d := by
  rw [sq, two_mul]
  exact deg_le_mul hP hP

private lemma deg_le_cube {P : K[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    (P ^ 3).natDegree ≤ 3 * d := by
  rw [show P ^ 3 = P * (P ^ 2) by ring, show 3 * d = d + 2 * d by omega]
  exact deg_le_mul hP (deg_le_sq hP)

private lemma coeff_mul_top {P Q : K[X]} {d₁ d₂ : ℕ}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    (P * Q).coeff (d₁ + d₂) = P.coeff d₁ * Q.coeff d₂ := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (d₁, d₂) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases hi : d₁ < i
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hi), zero_mul]
    · have hj : d₂ < j := by
        by_contra hj
        apply hne
        ext <;> dsimp only <;> omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hj), mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))

private lemma coeff_sq_top {P : K[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    (P ^ 2).coeff (2 * d) = P.coeff d ^ 2 := by
  rw [sq, sq, two_mul]
  exact coeff_mul_top hP hP

private lemma coeff_cube_top {P : K[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    (P ^ 3).coeff (3 * d) = P.coeff d ^ 3 := by
  rw [show P ^ 3 = P * P ^ 2 by ring, show P.coeff d ^ 3 = P.coeff d * P.coeff d ^ 2 by ring,
    show 3 * d = d + 2 * d by omega]
  rw [coeff_mul_top hP (deg_le_sq hP), coeff_sq_top hP]

private lemma ne_zero_of_coeff_ne_zero {P : K[X]} {d : ℕ} (h : P.coeff d ≠ 0) : P ≠ 0 := by
  intro h0; rw [h0, coeff_zero] at h; exact h rfl

private lemma u_sq_eq (W : WeierstrassCurve.Affine K) {x y : K} (heq : W.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination 4 * heq

private lemma addX_from_S (W : WeierstrassCurve.Affine K) (x₁ x₂ ℓ : K) :
    W.addX x₁ x₂ ℓ = ((2 * ℓ + W.a₁) ^ 2 - W.b₂) / 4 - x₁ - x₂ := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.b₂]
  ring

private lemma u_add_from_S (W : WeierstrassCurve.Affine K) (x₁ x₂ y₁ ℓ : K) :
    2 * W.addY x₁ x₂ y₁ ℓ + W.a₁ * W.addX x₁ x₂ ℓ + W.a₃ =
      -(2 * y₁ + W.a₁ * x₁ + W.a₃) - (2 * ℓ + W.a₁) * (W.addX x₁ x₂ ℓ - x₁) := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY]
  ring

private lemma two_slope_add_a₁_ne (W : WeierstrassCurve.Affine K) {x₁ x₂ y₁ y₂ : K}
    (hx : x₁ ≠ x₂) :
    2 * W.slope x₁ x₂ y₁ y₂ + W.a₁ =
      ((2 * y₁ + W.a₁ * x₁ + W.a₃) - (2 * y₂ + W.a₁ * x₂ + W.a₃)) / (x₁ - x₂) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  field_simp [hne]
  ring

private lemma two_slope_add_a₁_eq (W : WeierstrassCurve.Affine K) {x y : K}
    (hu : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    2 * W.slope x x y y + W.a₁ = (6 * x ^ 2 + W.b₂ * x + W.b₄) / (2 * y + W.a₁ * x + W.a₃) := by
  have hny : y ≠ W.negY x y := by
    simp only [WeierstrassCurve.Affine.negY]
    intro h
    exact hu (by linear_combination h)
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hny]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.Affine.negY]
  have hden : y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ := by ring
  rw [hden]
  apply mul_right_cancel₀ hu
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu]
  ring

private lemma y_from_u (W : WeierstrassCurve.Affine K) (x y : K) :
    y = ((2 * y + W.a₁ * x + W.a₃) - W.a₁ * x - W.a₃) / 2 := by
  ring

private lemma nsmul_rational_formula (W : WeierstrassCurve.Affine K) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (N D M E : K[X]) (dD dE : ℕ),
        N.natDegree ≤ dD + 1 ∧ D.natDegree ≤ dD ∧
        M.natDegree ≤ dE ∧ E.natDegree ≤ dE ∧
        D.coeff dD ≠ 0 ∧ E.coeff dE ≠ 0 ∧
        (n : K) ^ 2 * N.coeff (dD + 1) = D.coeff dD ∧
        (n : K) ^ 3 * M.coeff dE = E.coeff dE ∧
        ∀ (x y : K) (h : W.Nonsingular x y),
          D.eval x ≠ 0 → E.eval x ≠ 0 →
          ∃ h', n • (WeierstrassCurve.Affine.Point.some x y h) =
            WeierstrassCurve.Affine.Point.some
              (N.eval x / D.eval x)
              (((2 * y + W.a₁ * x + W.a₃) * (M.eval x / E.eval x) -
                W.a₁ * (N.eval x / D.eval x) - W.a₃) / 2) h' := by
  let F : K[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆
  let G : K[X] := C 6 * X ^ 2 + C W.b₂ * X + C W.b₄
  have hF_deg : F.natDegree ≤ 3 := by
    refine deg_le_add (deg_le_add (deg_le_add ?_ ?_) ?_) ?_
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have hF_coeff : F.coeff 3 = 4 := by
    simp [F, coeff_X_pow]
  have hF_eval : ∀ x : K, F.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    intro x; simp [F]
  have hG_deg : G.natDegree ≤ 2 := by
    refine deg_le_add (deg_le_add ?_ ?_) ?_
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have hG_coeff : G.coeff 2 = 6 := by
    simp [G, coeff_X_pow]
  have hG_eval : ∀ x : K, G.eval x = 6 * x ^ 2 + W.b₂ * x + W.b₄ := by
    intro x; simp [G]
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · -- n = 1
      refine ⟨X, 1, 1, 1, 0, 0, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, by simp, ?_⟩
      intro x y h _ _
      have hy_eq : ((2 * y + W.a₁ * x + W.a₃) * ((1 : K[X]).eval x / (1 : K[X]).eval x) -
          W.a₁ * ((X : K[X]).eval x / (1 : K[X]).eval x) - W.a₃) / 2 = y := by
        simp only [eval_X, eval_one, div_one, mul_one]; ring
      have hx_eq : (X : K[X]).eval x / (1 : K[X]).eval x = x := by simp
      refine ⟨by rw [hy_eq, hx_eq]; exact h, ?_⟩
      rw [one_nsmul, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx_eq.symm, hy_eq.symm⟩
    · rcases k with _ | m'
      · -- n = 2
        let D2 : K[X] := C 4 * F
        let N2 : K[X] := G ^ 2 - (C 8 * X + C W.b₂) * F
        let E2 : K[X] := F * D2
        let M2 : K[X] := -E2 - G * (N2 - X * D2)
        have h8X_deg : (C 8 * X + C W.b₂ : K[X]).natDegree ≤ 1 :=
          deg_le_add ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
        have h8X_coeff : (C 8 * X + C W.b₂ : K[X]).coeff 1 = 8 := by simp
        have hD2_deg : D2.natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans hF_deg
        have hD2_coeff : D2.coeff 3 = 16 := by simp [D2, hF_coeff]; norm_num
        have hN2_deg : N2.natDegree ≤ 4 :=
          deg_le_sub (deg_le_sq hG_deg) (by simpa using deg_le_mul h8X_deg hF_deg)
        have hN2_coeff : N2.coeff 4 = 4 := by
          dsimp [N2]
          rw [coeff_sub, show (4 : ℕ) = 2 * 2 by rfl, coeff_sq_top hG_deg,
            show (2 * 2 : ℕ) = 1 + 3 by rfl, coeff_mul_top h8X_deg hF_deg,
            hG_coeff, h8X_coeff, hF_coeff]
          norm_num
        have hE2_deg : E2.natDegree ≤ 6 := deg_le_mul hF_deg hD2_deg
        have hE2_coeff : E2.coeff 6 = 64 := by
          dsimp [E2]
          rw [show (6 : ℕ) = 3 + 3 by rfl, coeff_mul_top hF_deg hD2_deg, hF_coeff, hD2_coeff]
          norm_num
        have hXD2_deg : (X * D2).natDegree ≤ 4 := by
          simpa [Nat.add_comm] using deg_le_mul (natDegree_X_le (R := K)) hD2_deg
        have hXD2_coeff : (X * D2).coeff 4 = 16 := by
          rw [show (4 : ℕ) = 1 + 3 by rfl, coeff_mul_top natDegree_X_le hD2_deg, coeff_X_one,
            one_mul, hD2_coeff]
        have hQ2_deg : (N2 - X * D2).natDegree ≤ 4 := deg_le_sub hN2_deg hXD2_deg
        have hM2_deg : M2.natDegree ≤ 6 :=
          deg_le_sub (by simpa using hE2_deg) (by simpa using deg_le_mul hG_deg hQ2_deg)
        have hM2_coeff : M2.coeff 6 = 8 := by
          dsimp [M2]
          have hmul6 : (G * (N2 - X * D2)).coeff 6 = G.coeff 2 * (N2 - X * D2).coeff 4 :=
            coeff_mul_top hG_deg hQ2_deg
          rw [coeff_sub, coeff_neg, hmul6, coeff_sub, hE2_coeff, hG_coeff, hN2_coeff, hXD2_coeff]
          norm_num
        refine ⟨N2, D2, M2, E2, 3, 6, hN2_deg, hD2_deg, hM2_deg, hE2_deg,
          by rw [hD2_coeff]; norm_num, by rw [hE2_coeff]; norm_num,
          by rw [hN2_coeff, hD2_coeff]; norm_num, by rw [hM2_coeff, hE2_coeff]; norm_num, ?_⟩
        intro x y h hD2x hE2x
        have hFx : F.eval x ≠ 0 := by
          intro h0; apply hD2x; simp [D2, h0]
        set u : K := 2 * y + W.a₁ * x + W.a₃ with hu_def
        have hu2 : u ^ 2 = F.eval x := by rw [hF_eval]; exact u_sq_eq W h.1
        have hu_ne : u ≠ 0 := by
          intro h0; apply hFx; rw [← hu2, h0]; ring
        have hny : y ≠ W.negY x y := by
          simp only [WeierstrassCurve.Affine.negY]; intro h'; exact hu_ne (by linear_combination h')
        have hne : ¬(x = x ∧ y = W.negY x y) := fun h' ↦ hny h'.2
        rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some hne]
        generalize_proofs _ hns
        have hS : 2 * W.slope x x y y + W.a₁ = G.eval x / u := by
          rw [two_slope_add_a₁_eq W hu_ne, hG_eval]
        have hx2 : W.addX x x (W.slope x x y y) = N2.eval x / D2.eval x := by
          rw [addX_from_S, hS, div_pow, hu2]
          simp only [N2, D2, eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X]
          field_simp [hFx]
          ring
        have hu_new : 2 * W.addY x x y (W.slope x x y y) + W.a₁ * W.addX x x (W.slope x x y y) + W.a₃ =
            u * (M2.eval x / E2.eval x) := by
          rw [u_add_from_S, hS, hx2]
          simp only [M2, E2, eval_sub, eval_neg, eval_mul, eval_X]
          have hE2x' : F.eval x * D2.eval x ≠ 0 := mul_ne_zero hFx hD2x
          field_simp [hu_ne, hFx, hD2x, hE2x']
          linear_combination (G.eval x * (N2.eval x - x * D2.eval x)) * hu2
        have hy2 : W.addY x x y (W.slope x x y y) =
            (u * (M2.eval x / E2.eval x) - W.a₁ * (N2.eval x / D2.eval x) - W.a₃) / 2 := by
          rw [y_from_u W (W.addX x x (W.slope x x y y)) (W.addY x x y (W.slope x x y y)),
            hu_new, hx2]
        refine ⟨by rw [← hy2, ← hx2]; exact hns, ?_⟩
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx2, hy2⟩
      · -- n = (m' + 2) + 1 ≥ 3
        let m : ℕ := m' + 2
        have hm1 : 1 ≤ m := by omega
        obtain ⟨N, D, M, E, dD, dE, hNd, hDd, hMd, hEd, hDc, hEc, hNc, hMc, hpt⟩ := ih hm1
        have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm2_ne : (1 : K) - (m : K) ^ 2 ≠ 0 := by
          have hgt : 1 < m := by omega
          have : (m : K) ^ 2 ≠ 1 := by
            intro h1
            have : (m ^ 2 : ℕ) = 1 := by exact_mod_cast h1
            nlinarith
          exact sub_ne_zero.mpr this.symm
        let Q : K[X] := N - X * D
        let R : K[X] := M - E
        let D' : K[X] := C 4 * D * E ^ 2 * Q ^ 2
        let N' : K[X] := F * R ^ 2 * D ^ 3 - (C W.b₂ * D + C 4 * N + C 4 * X * D) * E ^ 2 * Q ^ 2
        let E' : K[X] := E * Q * D'
        let M' : K[X] := -E' - R * D * (N' - X * D')
        have hXD_deg : (X * D).natDegree ≤ dD + 1 := by
          simpa [Nat.add_comm] using deg_le_mul (natDegree_X_le (R := K)) hDd
        have hXD_coeff : (X * D).coeff (dD + 1) = D.coeff dD := by
          rw [show dD + 1 = 1 + dD by omega, coeff_mul_top natDegree_X_le hDd, coeff_X_one, one_mul]
        have hQ_deg : Q.natDegree ≤ dD + 1 := deg_le_sub hNd hXD_deg
        have hQ_coeff : Q.coeff (dD + 1) = N.coeff (dD + 1) - D.coeff dD := by
          rw [coeff_sub, hXD_coeff]
        have hR_deg : R.natDegree ≤ dE := deg_le_sub hMd hEd
        have hR_coeff : R.coeff dE = M.coeff dE - E.coeff dE := coeff_sub _ _ _
        let dD' : ℕ := dD + 2 * dE + 2 * (dD + 1)
        let dE' : ℕ := dE + (dD + 1) + dD'
        have hD'_deg : D'.natDegree ≤ dD' := by
          dsimp [D', dD']
          exact deg_le_mul (deg_le_mul ((natDegree_C_mul_le _ _).trans hDd) (deg_le_sq hEd))
            (deg_le_sq hQ_deg)
        have hD'_coeff : D'.coeff dD' = 4 * D.coeff dD * E.coeff dE ^ 2 * Q.coeff (dD + 1) ^ 2 := by
          dsimp [D', dD']
          rw [coeff_mul_top (deg_le_mul ((natDegree_C_mul_le _ _).trans hDd) (deg_le_sq hEd))
              (deg_le_sq hQ_deg),
            coeff_mul_top ((natDegree_C_mul_le _ _).trans hDd) (deg_le_sq hEd),
            coeff_C_mul, coeff_sq_top hEd, coeff_sq_top hQ_deg]
        have hQ_ne : Q.coeff (dD + 1) ≠ 0 := by
          rw [hQ_coeff]
          intro h0
          have h1 : (m : K) ^ 2 * (N.coeff (dD + 1) - D.coeff dD) = 0 := by rw [h0, mul_zero]
          have h2 : ((1 : K) - (m : K) ^ 2) * D.coeff dD = 0 := by linear_combination h1 - hNc
          exact hm2_ne ((mul_eq_zero.mp h2).resolve_right hDc)
        have hD'_ne : D'.coeff dD' ≠ 0 := by
          rw [hD'_coeff]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hDc) (pow_ne_zero 2 hEc))
            (pow_ne_zero 2 hQ_ne)
        have hT1_deg : (F * R ^ 2 * D ^ 3).natDegree ≤ dD' + 1 := by
          have heq : 3 + 2 * dE + 3 * dD = dD' + 1 := by dsimp [dD']; omega
          rw [← heq]
          exact deg_le_mul (deg_le_mul hF_deg (deg_le_sq hR_deg)) (deg_le_cube hDd)
        have hT1_coeff : (F * R ^ 2 * D ^ 3).coeff (dD' + 1) =
            4 * R.coeff dE ^ 2 * D.coeff dD ^ 3 := by
          have heq : dD' + 1 = (3 + 2 * dE) + 3 * dD := by dsimp [dD']; omega
          rw [heq, coeff_mul_top (deg_le_mul hF_deg (deg_le_sq hR_deg)) (deg_le_cube hDd),
            coeff_mul_top hF_deg (deg_le_sq hR_deg), hF_coeff, coeff_sq_top hR_deg,
            coeff_cube_top hDd]
        have hmid_deg : (C W.b₂ * D + C 4 * N + C 4 * X * D).natDegree ≤ dD + 1 := by
          refine deg_le_add (deg_le_add ?_ ?_) ?_
          · exact ((natDegree_C_mul_le _ _).trans hDd).trans (Nat.le_succ _)
          · exact (natDegree_C_mul_le _ _).trans hNd
          · rw [mul_assoc]; exact (natDegree_C_mul_le _ _).trans hXD_deg
        have hmid_coeff : (C W.b₂ * D + C 4 * N + C 4 * X * D).coeff (dD + 1) =
            4 * N.coeff (dD + 1) + 4 * D.coeff dD := by
          rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
            coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hDd), mul_zero, zero_add,
            mul_assoc, coeff_C_mul, hXD_coeff]
        have hT2_deg : ((C W.b₂ * D + C 4 * N + C 4 * X * D) * E ^ 2 * Q ^ 2).natDegree ≤ dD' + 1 := by
          have heq : (dD + 1) + 2 * dE + 2 * (dD + 1) = dD' + 1 := by dsimp [dD']; omega
          rw [← heq]
          exact deg_le_mul (deg_le_mul hmid_deg (deg_le_sq hEd)) (deg_le_sq hQ_deg)
        have hT2_coeff : ((C W.b₂ * D + C 4 * N + C 4 * X * D) * E ^ 2 * Q ^ 2).coeff (dD' + 1) =
            (4 * N.coeff (dD + 1) + 4 * D.coeff dD) * E.coeff dE ^ 2 * Q.coeff (dD + 1) ^ 2 := by
          have heq : dD' + 1 = ((dD + 1) + 2 * dE) + 2 * (dD + 1) := by dsimp [dD']; omega
          rw [heq, coeff_mul_top (deg_le_mul hmid_deg (deg_le_sq hEd)) (deg_le_sq hQ_deg),
            coeff_mul_top hmid_deg (deg_le_sq hEd), hmid_coeff, coeff_sq_top hEd, coeff_sq_top hQ_deg]
        have hN'_deg : N'.natDegree ≤ dD' + 1 := deg_le_sub hT1_deg hT2_deg
        have hN'_coeff : ((m + 1 : ℕ) : K) ^ 2 * N'.coeff (dD' + 1) = D'.coeff dD' := by
          dsimp [N']
          rw [coeff_sub, hT1_coeff, hT2_coeff, hD'_coeff, hQ_coeff, hR_coeff]
          have hmN : N.coeff (dD + 1) = D.coeff dD / (m : K) ^ 2 :=
            eq_div_of_mul_eq (pow_ne_zero 2 hm_ne) (by rw [mul_comm]; exact hNc)
          have hmM : M.coeff dE = E.coeff dE / (m : K) ^ 3 :=
            eq_div_of_mul_eq (pow_ne_zero 3 hm_ne) (by rw [mul_comm]; exact hMc)
          rw [hmN, hmM]
          push_cast
          field_simp [hm_ne]
          ring
        have hE'_deg : E'.natDegree ≤ dE' := by
          dsimp [E', dE']
          exact deg_le_mul (deg_le_mul hEd hQ_deg) hD'_deg
        have hE'_coeff : E'.coeff dE' = E.coeff dE * Q.coeff (dD + 1) * D'.coeff dD' := by
          dsimp [E', dE']
          rw [coeff_mul_top (deg_le_mul hEd hQ_deg) hD'_deg, coeff_mul_top hEd hQ_deg]
        have hE'_ne : E'.coeff dE' ≠ 0 := by
          rw [hE'_coeff]
          exact mul_ne_zero (mul_ne_zero hEc hQ_ne) hD'_ne
        have hXD'_deg : (X * D').natDegree ≤ dD' + 1 := by
          simpa [Nat.add_comm] using deg_le_mul (natDegree_X_le (R := K)) hD'_deg
        have hXD'_coeff : (X * D').coeff (dD' + 1) = D'.coeff dD' := by
          rw [show dD' + 1 = 1 + dD' by omega, coeff_mul_top natDegree_X_le hD'_deg, coeff_X_one, one_mul]
        have hQ'_deg : (N' - X * D').natDegree ≤ dD' + 1 := deg_le_sub hN'_deg hXD'_deg
        have hQ'_coeff : (N' - X * D').coeff (dD' + 1) = N'.coeff (dD' + 1) - D'.coeff dD' := by
          rw [coeff_sub, hXD'_coeff]
        have hM'_deg : M'.natDegree ≤ dE' := by
          dsimp [M']
          have heq : (dE + dD) + (dD' + 1) = dE' := by dsimp [dE']; omega
          refine deg_le_sub (by simpa using hE'_deg) ?_
          rw [← heq]
          exact deg_le_mul (deg_le_mul hR_deg hDd) hQ'_deg
        have hM'_coeff : ((m + 1 : ℕ) : K) ^ 3 * M'.coeff dE' = E'.coeff dE' := by
          dsimp [M']
          have heq : dE' = (dE + dD) + (dD' + 1) := by dsimp [dE']; omega
          rw [coeff_sub, coeff_neg, heq, coeff_mul_top (deg_le_mul hR_deg hDd) hQ'_deg,
            coeff_mul_top hR_deg hDd, ← heq, hQ'_coeff, hE'_coeff, hQ_coeff, hR_coeff]
          have hmN : N.coeff (dD + 1) = D.coeff dD / (m : K) ^ 2 :=
            eq_div_of_mul_eq (pow_ne_zero 2 hm_ne) (by rw [mul_comm]; exact hNc)
          have hmM : M.coeff dE = E.coeff dE / (m : K) ^ 3 :=
            eq_div_of_mul_eq (pow_ne_zero 3 hm_ne) (by rw [mul_comm]; exact hMc)
          have hmN' : N'.coeff (dD' + 1) = D'.coeff dD' / ((m + 1 : ℕ) : K) ^ 2 :=
            eq_div_of_mul_eq (pow_ne_zero 2 hm1_ne) (by rw [mul_comm]; exact hN'_coeff)
          rw [hmN, hmM, hmN']
          push_cast
          field_simp [hm_ne, hm1_ne]
          ring
        refine ⟨N', D', M', E', dD', dE', hN'_deg, hD'_deg, hM'_deg, hE'_deg, hD'_ne, hE'_ne,
          hN'_coeff, hM'_coeff, ?_⟩
        intro x y h hD'x hE'x
        have hDx : D.eval x ≠ 0 := by
          intro h0; apply hD'x; simp [D', h0]
        have hEx : E.eval x ≠ 0 := by
          intro h0; apply hD'x; simp [D', h0]
        have hQx : Q.eval x ≠ 0 := by
          intro h0; apply hD'x; simp [D', h0]
        obtain ⟨hm_ns, hm_eq⟩ := hpt x y h hDx hEx
        set u : K := 2 * y + W.a₁ * x + W.a₃ with hu_def
        set xm : K := N.eval x / D.eval x with hxm_def
        set ym : K := (u * (M.eval x / E.eval x) - W.a₁ * xm - W.a₃) / 2 with hym_def
        have hxm_ne : xm ≠ x := by
          intro hxeq
          apply hQx
          simp only [Q, eval_sub, eval_mul, eval_X]
          have hNx : N.eval x = x * D.eval x := by
            have := congrArg (· * D.eval x) hxeq
            simpa [xm, div_mul_cancel₀ _ hDx] using this
          exact sub_eq_zero.mpr hNx
        have hne_add : ¬(xm = x ∧ ym = W.negY x y) := fun h' ↦ hxm_ne h'.1
        rw [succ_nsmul, hm_eq, WeierstrassCurve.Affine.Point.add_some hne_add]
        generalize_proofs _ hns
        have hum : 2 * ym + W.a₁ * xm + W.a₃ = u * (M.eval x / E.eval x) := by
          dsimp [ym]; ring
        have hS : 2 * W.slope xm x ym y + W.a₁ = u * (R.eval x * D.eval x) / (E.eval x * Q.eval x) := by
          rw [two_slope_add_a₁_ne W hxm_ne, hum]
          simp only [R, Q, xm, eval_sub, eval_mul, eval_X]
          have hxm_sub : N.eval x / D.eval x - x ≠ 0 := sub_ne_zero.mpr hxm_ne
          field_simp [hDx, hEx, hQx, hxm_sub]
          ring
        have hu2 : u ^ 2 = F.eval x := by rw [hF_eval]; exact u_sq_eq W h.1
        have hx' : W.addX xm x (W.slope xm x ym y) = N'.eval x / D'.eval x := by
          rw [addX_from_S, hS]
          simp only [N', D', xm, eval_sub, eval_mul, eval_add, eval_pow, eval_C, eval_X]
          have hD'x' : 4 * D.eval x * E.eval x ^ 2 * Q.eval x ^ 2 ≠ 0 := by
            simpa [D'] using hD'x
          field_simp [hDx, hEx, hQx, hD'x']
          linear_combination (R.eval x ^ 2 * D.eval x ^ 3) * hu2
        have hu' : 2 * W.addY xm x ym (W.slope xm x ym y) +
            W.a₁ * W.addX xm x (W.slope xm x ym y) + W.a₃ =
            u * (M'.eval x / E'.eval x) := by
          have haddY :
              2 * W.addY xm x ym (W.slope xm x ym y) +
                W.a₁ * W.addX xm x (W.slope xm x ym y) + W.a₃ =
              -u - (2 * W.slope xm x ym y + W.a₁) * (W.addX xm x (W.slope xm x ym y) - x) := by
            rw [u_add_from_S, hum]
            have hS' : (2 * W.slope xm x ym y + W.a₁) * (xm - x) = u * (M.eval x / E.eval x) - u := by
              rw [two_slope_add_a₁_ne W hxm_ne, hum]
              exact div_mul_cancel₀ _ (sub_ne_zero.mpr hxm_ne)
            linear_combination hS'
          rw [haddY, hS, hx']
          simp only [M', E', eval_sub, eval_neg, eval_mul, eval_X]
          have hE'x' : E.eval x * Q.eval x * D'.eval x ≠ 0 := by simpa [E'] using hE'x
          field_simp [hEx, hQx, hD'x, hE'x']
        have hy' : W.addY xm x ym (W.slope xm x ym y) =
            (u * (M'.eval x / E'.eval x) - W.a₁ * (N'.eval x / D'.eval x) - W.a₃) / 2 := by
          rw [y_from_u W (W.addX xm x (W.slope xm x ym y)) (W.addY xm x ym (W.slope xm x ym y)),
            hu', hx']
        refine ⟨by rw [← hy', ← hx']; exact hns, ?_⟩
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hx', hy'⟩

end OMA.WeakBSDFiniteTorsion

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  open OMA.WeakBSDFiniteTorsion in
  intro E _ p hp
  let W : WeierstrassCurve.Affine K := E.baseChange K
  obtain ⟨N, D, M, Epoly, dD, dE, _, _, _, _, hDc, hEc, _, _, hpt⟩ :=
    nsmul_rational_formula W p hp.one_le
  have hD_ne : D ≠ 0 := ne_zero_of_coeff_ne_zero hDc
  have hE_ne : Epoly ≠ 0 := ne_zero_of_coeff_ne_zero hEc
  have hDE_ne : D * Epoly ≠ 0 := mul_ne_zero hD_ne hE_ne
  let quad (x : K) : K[X] :=
    X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hquad_ne : ∀ x : K, quad x ≠ 0 := by
    intro x
    apply ne_zero_of_coeff_ne_zero (d := 2)
    simp only [quad, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hmem_quad : ∀ {x y : K}, W.Equation x y → y ∈ (quad x).roots.toFinset := by
    intro x y heq
    rw [Multiset.mem_toFinset, mem_roots (hquad_ne x), IsRoot.def]
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [quad, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X]
    linear_combination heq
  let T := Option (Σ x : (D * Epoly).roots.toFinset, (quad x.1).roots.toFinset)
  have : Finite T := by dsimp [T]; infer_instance
  let encAux : (Q : W.Point) → p • Q = 0 → T := fun Q hQ ↦
    match Q, hQ with
    | .zero, _ => none
    | .some x y h, hQ =>
      have hx_root : x ∈ (D * Epoly).roots.toFinset := by
        rw [Multiset.mem_toFinset, mem_roots hDE_ne, IsRoot.def, eval_mul]
        by_contra hne
        have hDx : D.eval x ≠ 0 := left_ne_zero_of_mul hne
        have hEx : Epoly.eval x ≠ 0 := right_ne_zero_of_mul hne
        obtain ⟨h', hsmul⟩ := hpt x y h hDx hEx
        rw [hsmul] at hQ
        exact WeierstrassCurve.Affine.Point.some_ne_zero h' hQ
      some ⟨⟨x, hx_root⟩, ⟨y, hmem_quad h.1⟩⟩
  have hEncInj : ∀ (Q₁ Q₂ : W.Point) (h₁ : p • Q₁ = 0) (h₂ : p • Q₂ = 0),
      encAux Q₁ h₁ = encAux Q₂ h₂ → Q₁ = Q₂ := by
    intro Q₁ Q₂ h₁ h₂ hEq
    cases Q₁ with
    | zero =>
      cases Q₂ with
      | zero => rfl
      | some x₂ y₂ hn₂ => simp [encAux] at hEq
    | some x₁ y₁ hn₁ =>
      cases Q₂ with
      | zero => simp [encAux] at hEq
      | some x₂ y₂ hn₂ =>
        simp only [encAux] at hEq
        injection hEq with hSig
        rw [Sigma.mk.inj_iff] at hSig
        have hx : x₁ = x₂ := congrArg Subtype.val hSig.1
        subst hx
        have hy : y₁ = y₂ := congrArg Subtype.val (eq_of_heq hSig.2)
        subst hy
        rfl
  refine Finite.of_injective (fun P : {P : E.galoisRepresentation // p • P = 0} ↦ encAux P.1 P.2) ?_
  rintro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ hEq
  exact Subtype.ext (hEncInj Q₁ Q₂ hQ₁ hQ₂ hEq)
