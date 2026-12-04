import OMAStatements.S_mo_233082

namespace OMA.X_mo_233082

open Matrix OMA.S_mo_233082
open scoped Matrix

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem tr_star {n : ℕ} (A : Mat n) : star A = Aᵀ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem spectral {n : ℕ} (A : Mat n) (hA : A.PosDef) :
    ∃ U : Mat n, ∃ d : Fin n → ℝ, IsUnit U ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      (∀ i, 0 < d i) ∧ A = U * diagonal d * Uᵀ := by
  let v := hA.isHermitian.eigenvectorUnitary
  let U : Mat n := v
  have ht : (↑(star v) : Mat n) = Uᵀ := by
    rw [Unitary.coe_star, tr_star]
  refine ⟨U, hA.isHermitian.eigenvalues, Unitary.isUnit_coe, ?_, ?_, hA.eigenvalues_pos, ?_⟩
  · simpa only [Unitary.coe_star, tr_star] using Unitary.coe_star_mul_self v
  · simpa only [Unitary.coe_star, tr_star] using Unitary.coe_mul_star_self v
  · change A = (↑v : Mat n) * diagonal hA.isHermitian.eigenvalues * Uᵀ
    rw [← ht]
    exact hA.isHermitian.spectral_theorem

private theorem cong_pos {n : ℕ} {A U : Mat n} (hA : A.PosDef) (hU : IsUnit U) :
    (Uᵀ * A * U).PosDef := by
  rw [← tr_star]
  exact hU.posDef_star_left_conjugate_iff.mpr hA

private theorem chart {n : ℕ} (A C : Mat n) (hA : A.PosDef) (hC : C.PosDef) :
    ∃ T : Mat n, ∃ d : Fin n → ℝ, IsUnit T ∧ A = T * Tᵀ ∧ Tᵀ * C * T = diagonal d ∧
      (∀ i, 0 < d i) := by
  obtain ⟨U, a, hU, _, _, ha, hA'⟩ := spectral A hA
  let S := U * diagonal (Real.sqrt ∘ a)
  have hdiag : (diagonal (Real.sqrt ∘ a)).PosDef :=
    posDef_diagonal_iff.mpr fun i => Real.sqrt_pos.mpr (ha i)
  have hS : IsUnit S := hU.mul hdiag.isUnit
  have hSS : A = S * Sᵀ := by
    rw [hA']
    unfold S
    rw [transpose_mul, diagonal_transpose]
    calc
      U * diagonal a * Uᵀ =
          U * diagonal (fun i => Real.sqrt (a i) * Real.sqrt (a i)) * Uᵀ := by
        have he : a = fun i => Real.sqrt (a i) * Real.sqrt (a i) := by
          funext i
          exact (Real.mul_self_sqrt (ha i).le).symm
        rw [← he]
      _ = (U * diagonal (Real.sqrt ∘ a)) * (diagonal (Real.sqrt ∘ a) * Uᵀ) := by
        rw [← diagonal_mul_diagonal]
        noncomm_ring
  obtain ⟨V, d, hV, hVT, hTV, hd, hD⟩ := spectral (Sᵀ * C * S) (cong_pos hC hS)
  refine ⟨S*V, d, hS.mul hV, ?_, ?_, hd⟩
  · rw [hSS, show (S*V)ᵀ = Vᵀ*Sᵀ from transpose_mul _ _]
    calc
      S * Sᵀ = S * (V * Vᵀ) * Sᵀ := by rw [hTV, mul_one]
      _ = S * V * (Vᵀ * Sᵀ) := by noncomm_ring
  · rw [transpose_mul]
    calc
      (Vᵀ * Sᵀ) * C * (S*V) = Vᵀ * (Sᵀ * C * S) * V := by noncomm_ring
      _ = (Vᵀ * V) * diagonal d * (Vᵀ * V) := by rw [hD]; noncomm_ring
      _ = diagonal d := by rw [hVT, one_mul, mul_one]

private theorem diagonal_inverse {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hd i]
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

private theorem scalar_best {d : ℝ} (hd : 0 < d) :
    0 < best d ∧ best d + d / best d - 1 = max 0 (2 * Real.sqrt d - 1) := by
  have hr := Real.sqrt_pos.mpr hd
  have hsq := Real.sq_sqrt hd.le
  unfold best
  split
  next h =>
    let x := (1 + Real.sqrt (1-4*d))/2
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : x^2 - x + d = 0 := by
      have hh := Real.sq_sqrt (show 0 ≤ 1-4*d by linarith)
      dsimp [x]
      nlinarith
    have hmax : max 0 (2 * Real.sqrt d - 1) = 0 := by
      apply max_eq_left
      nlinarith
    refine ⟨hx, ?_⟩
    change x + d / x - 1 = _
    rw [hmax]
    field_simp
    nlinarith
  next h =>
    have he : d / Real.sqrt d = Real.sqrt d := by
      apply (div_eq_iff hr.ne').mpr
      nlinarith
    rw [he, max_eq_right (by nlinarith)]
    exact ⟨hr, by ring⟩

private theorem inverse_diag_bound {n : ℕ} {Y : Mat n} (hY : Y.PosDef) (i : Fin n) :
    1 ≤ Y i i * Y⁻¹ i i := by
  let δ := diagonal (fun _ : Fin n => (Y i i)⁻¹)
  let P := Y⁻¹ - δ
  have hs : (Y⁻¹)ᵀ = Y⁻¹ := isHermitian_iff_isSymm.mp hY.inv.isHermitian
  have hP : Pᵀ = P := by simp [P, δ, hs, transpose_sub]
  have hi := hY.isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det Y).mp hi
  have hL := Y.nonsing_inv_mul hd
  have hR := Y.mul_nonsing_inv hd
  have hnon : 0 ≤ (Pᵀ * Y * P) i i := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hY.posSemidef.conjTranspose_mul_mul_same P).diag_nonneg
  have he : Pᵀ * Y * P = Y⁻¹ - δ - δ + δ * Y * δ := by
    rw [hP]
    unfold P
    calc
      (Y⁻¹-δ)*Y*(Y⁻¹-δ) = (Y⁻¹*Y)*Y⁻¹ - (Y⁻¹*Y)*δ - δ*(Y*Y⁻¹) + δ*Y*δ := by
        noncomm_ring
      _ = _ := by rw [hL, hR, one_mul, one_mul, mul_one]
  rw [he] at hnon
  have hp : 0 < Y i i := hY.diag_pos
  simp only [Matrix.add_apply, Matrix.sub_apply, δ, diagonal_apply_eq, mul_diagonal,
    diagonal_mul, inv_mul_cancel₀ hp.ne', one_mul] at hnon
  have hle : (Y i i)⁻¹ ≤ Y⁻¹ i i := by linarith
  have hh := mul_le_mul_of_nonneg_left hle hp.le
  rwa [mul_inv_cancel₀ hp.ne'] at hh

private theorem scalar_bound {x y d : ℝ} (hx : 0 < x) (hd : 0 < d) (hxy : 1 ≤ x*y) :
    (max 0 (2 * Real.sqrt d - 1))^2 ≤ (x + y*d - 1)^2 := by
  have hs := Real.sq_sqrt hd.le
  have hmul := mul_le_mul_of_nonneg_left hxy hd.le
  have hpos : 0 ≤ x * (x + y*d - 2*Real.sqrt d) := by
    nlinarith [sq_nonneg (x - Real.sqrt d)]
  have hle : 2 * Real.sqrt d - 1 ≤ x + y*d - 1 := by
    have h' := nonneg_of_mul_nonneg_right hpos hx
    linarith
  by_cases h : 2 * Real.sqrt d - 1 ≤ 0
  · rw [max_eq_left h, zero_pow (by decide)]
    positivity
  · rw [max_eq_right (le_of_not_ge h)]
    nlinarith

private theorem normal_form {n : ℕ} {A C T : Mat n} {d : Fin n → ℝ}
    (hT : IsUnit T) (hA : A = T*Tᵀ) (hC : Tᵀ * C * T = diagonal d)
    (X : Mat n) (Y : Mat n) (hY : Y = Tᵀ*X*T) :
    T⁻¹ * (A*X + X⁻¹*C - 1) * T = Y + Y⁻¹ * diagonal d - 1 := by
  have hL := T.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have htr : IsUnit Tᵀ := (Matrix.isUnit_transpose T).mpr hT
  have hLT := Tᵀ.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det Tᵀ).mp htr)
  have hAX : T⁻¹*(A*X)*T = Y := by
    rw [hA, hY]
    calc
      T⁻¹*(T*Tᵀ*X)*T = (T⁻¹*T)*(Tᵀ*X*T) := by noncomm_ring
      _ = _ := by rw [hL, one_mul]
  have hXC : Y⁻¹ * diagonal d = T⁻¹*(X⁻¹*C)*T := by
    rw [hY, ← hC, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    calc
      T⁻¹ * (X⁻¹ * Tᵀ⁻¹) * (Tᵀ*C*T) = T⁻¹ * (X⁻¹ * ((Tᵀ⁻¹*Tᵀ) * C)) * T := by
        noncomm_ring
      _ = _ := by rw [hLT, one_mul]
  calc
    T⁻¹ * (A*X + X⁻¹*C - 1) * T =
      T⁻¹*(A*X)*T + T⁻¹*(X⁻¹*C)*T - T⁻¹*T := by noncomm_ring
    _ = _ := by rw [hAX, ← hXC, hL]

private theorem lower {n : ℕ} {Y : Mat n} (hY : Y.PosDef) {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) :
    (∑ i, (max 0 (2 * Real.sqrt (d i) - 1))^2) ≤
      ∑ i, ∑ j, ((Y+Y⁻¹*diagonal d-1) i j)^2 := by
  let E := Y+Y⁻¹*diagonal d-1
  calc
    (∑ i, (max 0 (2 * Real.sqrt (d i) - 1))^2) ≤ ∑ i, (E i i)^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa [E, mul_diagonal] using scalar_bound hY.diag_pos (hd i) (inverse_diag_bound hY i)
    _ ≤ ∑ i, ∑ j, (E i j)^2 :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun j _ => sq_nonneg (E i j)) (Finset.mem_univ i)

private theorem exact_value {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    let Y := diagonal (best ∘ d)
    (∑ i, ∑ j, ((Y+Y⁻¹*diagonal d-1) i j)^2) =
      ∑ i, (max 0 (2 * Real.sqrt (d i) - 1))^2 := by
  let b : Fin n → ℝ := best ∘ d
  change (∑ i, ∑ j, ((diagonal b + (diagonal b)⁻¹*diagonal d-1) i j)^2) = _
  rw [diagonal_inverse (d := b) (fun i => (scalar_best (hd i)).1.ne'), diagonal_mul_diagonal,
    diagonal_add]
  have h1 : (1 : Mat n) = diagonal (fun _ => 1) := diagonal_one.symm
  rw [h1, diagonal_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [diagonal_apply_eq, Function.comp_apply, b]
    rw [← div_eq_inv_mul, (scalar_best (hd i)).2]
  · intro j _ hj
    simp [diagonal_apply_ne _ hj.symm]
  · simp

end OMA.X_mo_233082

theorem OMA.solution : type_of% @OMA.S_mo_233082.main := by
  open Matrix OMA.S_mo_233082 OMA.X_mo_233082 in
  intro n A C hA hC
  obtain ⟨T,d,hT,hA',hC',hd⟩ := OMA.X_mo_233082.chart A C hA hC
  refine ⟨T,d,hT,hA',hC',hd,?_⟩
  dsimp only
  let G := diagonal (best ∘ d)
  let B := Tᵀ⁻¹ * G * T⁻¹
  have hG : G.PosDef := Matrix.posDef_diagonal_iff.mpr (fun i => (OMA.X_mo_233082.scalar_best (hd i)).1)
  have hB : B.PosDef := by
    unfold B
    rw [← Matrix.transpose_nonsing_inv]
    exact OMA.X_mo_233082.cong_pos hG (Matrix.isUnit_nonsing_inv_iff.mpr hT)
  have hBy : G = Tᵀ * B * T := by
    have hR := T.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det T).mp hT)
    have hL := Tᵀ.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det Tᵀ).mp ((Matrix.isUnit_transpose T).mpr hT))
    unfold B
    symm
    calc
      Tᵀ * (Tᵀ⁻¹ * G * T⁻¹) * T = (Tᵀ*Tᵀ⁻¹) * G * (T⁻¹*T) := by noncomm_ring
      _ = _ := by rw [hR, hL, one_mul, mul_one]
  have hEq : loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1))^2 := by
    unfold loss
    dsimp only
    rw [OMA.X_mo_233082.normal_form hT hA' hC' B G hBy]
    exact OMA.X_mo_233082.exact_value hd
  change B.PosDef ∧ loss A B C T = _ ∧ _
  refine ⟨hB, hEq, fun X hX => ?_⟩
  rw [hEq, loss]
  rw [OMA.X_mo_233082.normal_form hT hA' hC' X _ rfl]
  exact OMA.X_mo_233082.lower (OMA.X_mo_233082.cong_pos hX hT) hd
