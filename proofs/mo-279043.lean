import OMAStatements.S_mo_279043

namespace OMA.P_mo_279043

open OMA.S_mo_279043

/-! ### Section 1: Homography Action and Cross-Ratio Invariance over Any Commutative Ring -/

section RingHomography

variable {R : Type} [CommRing R]

private lemma mul_unit_inv_eq {x : R} (hx : IsUnit x) : x * ↑hx.unit⁻¹ = 1 := by
  have h : (hx.unit : R) * ↑hx.unit⁻¹ = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [IsUnit.unit_spec] at h
  exact h

private lemma eq_of_mul_isUnit {a b d : R} (hd : IsUnit d) (h : a * d = b * d) : a = b := by
  have h' := congr_arg (fun y : R => y * (↑hd.unit⁻¹ : R)) h
  simpa [mul_assoc, mul_unit_inv_eq hd] using h'

private lemma homographyAct_mul_denom (M : Matrix.GeneralLinearGroup (Fin 2) R) (z : R)
    (hz : IsUnit (M.1 1 0 * z + M.1 1 1)) :
    homographyAct M z hz * (M.1 1 0 * z + M.1 1 1) = M.1 0 0 * z + M.1 0 1 := by
  unfold homographyAct
  rw [mul_assoc, mul_comm (↑hz.unit⁻¹ : R), mul_unit_inv_eq hz, mul_one]

private lemma homographyAct_comp (M₁ M₂ : Matrix.GeneralLinearGroup (Fin 2) R) (z : R)
    (h₂ : IsUnit (M₂.1 1 0 * z + M₂.1 1 1))
    (h₁ : IsUnit (M₁.1 1 0 * homographyAct M₂ z h₂ + M₁.1 1 1))
    (h₁₂ : IsUnit ((M₁ * M₂).1 1 0 * z + (M₁ * M₂).1 1 1)) :
    homographyAct (M₁ * M₂) z h₁₂ = homographyAct M₁ (homographyAct M₂ z h₂) h₁ := by
  set d₂ : R := M₂.1 1 0 * z + M₂.1 1 1
  set n₂ : R := M₂.1 0 0 * z + M₂.1 0 1
  set d₁ : R := M₁.1 1 0 * homographyAct M₂ z h₂ + M₁.1 1 1
  set d₁₂ : R := (M₁ * M₂).1 1 0 * z + (M₁ * M₂).1 1 1
  have hmul_den : d₁ * d₂ = d₁₂ := by
    have hact : homographyAct M₂ z h₂ * d₂ = n₂ := homographyAct_mul_denom M₂ z h₂
    have hcomp : d₁₂ = M₁.1 1 0 * n₂ + M₁.1 1 1 * d₂ := by
      change (M₁.1 * M₂.1) 1 0 * z + (M₁.1 * M₂.1) 1 1 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, d₂, n₂]
      ring
    rw [hcomp, ← hact]
    dsimp only [d₁]
    ring
  have hmul_num : (M₁.1 0 0 * homographyAct M₂ z h₂ + M₁.1 0 1) * d₂ =
      (M₁ * M₂).1 0 0 * z + (M₁ * M₂).1 0 1 := by
    have hact : homographyAct M₂ z h₂ * d₂ = n₂ := homographyAct_mul_denom M₂ z h₂
    have hcomp : (M₁ * M₂).1 0 0 * z + (M₁ * M₂).1 0 1 = M₁.1 0 0 * n₂ + M₁.1 0 1 * d₂ := by
      change (M₁.1 * M₂.1) 0 0 * z + (M₁.1 * M₂.1) 0 1 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, d₂, n₂]
      ring
    rw [hcomp, ← hact]
    ring
  apply eq_of_mul_isUnit h₁₂
  rw [homographyAct_mul_denom (M₁ * M₂) z h₁₂]
  have hrhs : homographyAct M₁ (homographyAct M₂ z h₂) h₁ * d₁₂ =
      (M₁ * M₂).1 0 0 * z + (M₁ * M₂).1 0 1 := by
    rw [← hmul_den, ← mul_assoc, homographyAct_mul_denom M₁ (homographyAct M₂ z h₂) h₁, hmul_num]
  exact hrhs.symm

private lemma homographyAct_sub (M : Matrix.GeneralLinearGroup (Fin 2) R) (z₁ z₂ : R)
    (h₁ : IsUnit (M.1 1 0 * z₁ + M.1 1 1)) (h₂ : IsUnit (M.1 1 0 * z₂ + M.1 1 1)) :
    homographyAct M z₁ h₁ - homographyAct M z₂ h₂ =
      M.1.det * (z₁ - z₂) * (↑h₁.unit⁻¹ * ↑h₂.unit⁻¹) := by
  apply eq_of_mul_isUnit (h₁.mul h₂)
  set d₁ : R := M.1 1 0 * z₁ + M.1 1 1
  set d₂ : R := M.1 1 0 * z₂ + M.1 1 1
  have hlhs : (homographyAct M z₁ h₁ - homographyAct M z₂ h₂) * (d₁ * d₂) =
      (M.1 0 0 * z₁ + M.1 0 1) * d₂ - (M.1 0 0 * z₂ + M.1 0 1) * d₁ := by
    have h1 := homographyAct_mul_denom M z₁ h₁
    have h2 := homographyAct_mul_denom M z₂ h₂
    calc (homographyAct M z₁ h₁ - homographyAct M z₂ h₂) * (d₁ * d₂)
        = (homographyAct M z₁ h₁ * d₁) * d₂ - (homographyAct M z₂ h₂ * d₂) * d₁ := by ring
      _ = (M.1 0 0 * z₁ + M.1 0 1) * d₂ - (M.1 0 0 * z₂ + M.1 0 1) * d₁ := by rw [h1, h2]
  have hrhs : M.1.det * (z₁ - z₂) * (↑h₁.unit⁻¹ * ↑h₂.unit⁻¹) * (d₁ * d₂) =
      M.1.det * (z₁ - z₂) := by
    calc M.1.det * (z₁ - z₂) * (↑h₁.unit⁻¹ * ↑h₂.unit⁻¹) * (d₁ * d₂)
        = M.1.det * (z₁ - z₂) * ((d₁ * ↑h₁.unit⁻¹) * (d₂ * ↑h₂.unit⁻¹)) := by ring
      _ = M.1.det * (z₁ - z₂) * (1 * 1) := by rw [mul_unit_inv_eq h₁, mul_unit_inv_eq h₂]
      _ = M.1.det * (z₁ - z₂) := by ring
  rw [hlhs, hrhs, Matrix.det_fin_two]
  dsimp only [d₁, d₂]
  ring

private lemma crossRatio_homography (M : Matrix.GeneralLinearGroup (Fin 2) R) (z₁ z₂ z₃ z₄ : R)
    (h₁ : IsUnit (M.1 1 0 * z₁ + M.1 1 1)) (h₂ : IsUnit (M.1 1 0 * z₂ + M.1 1 1))
    (h₃ : IsUnit (M.1 1 0 * z₃ + M.1 1 1)) (h₄ : IsUnit (M.1 1 0 * z₄ + M.1 1 1))
    (h14 : IsUnit (z₁ - z₄)) (h23 : IsUnit (z₂ - z₃)) :
    ∃ (h14' : IsUnit (homographyAct M z₁ h₁ - homographyAct M z₄ h₄))
      (h23' : IsUnit (homographyAct M z₂ h₂ - homographyAct M z₃ h₃)),
      crossRatio (homographyAct M z₁ h₁) (homographyAct M z₂ h₂)
        (homographyAct M z₃ h₃) (homographyAct M z₄ h₄) h14' h23' =
        crossRatio z₁ z₂ z₃ z₄ h14 h23 := by
  have hdet : IsUnit M.1.det := (Matrix.isUnit_iff_isUnit_det M.1).mp M.isUnit
  have h14' : IsUnit (homographyAct M z₁ h₁ - homographyAct M z₄ h₄) := by
    rw [homographyAct_sub M z₁ z₄ h₁ h₄]
    exact (hdet.mul h14).mul (h₁.unit⁻¹.isUnit.mul h₄.unit⁻¹.isUnit)
  have h23' : IsUnit (homographyAct M z₂ h₂ - homographyAct M z₃ h₃) := by
    rw [homographyAct_sub M z₂ z₃ h₂ h₃]
    exact (hdet.mul h23).mul (h₂.unit⁻¹.isUnit.mul h₃.unit⁻¹.isUnit)
  refine ⟨h14', h23', ?_⟩
  apply eq_of_mul_isUnit ((h14'.mul h23').mul (h14.mul h23))
  set w₁ := homographyAct M z₁ h₁
  set w₂ := homographyAct M z₂ h₂
  set w₃ := homographyAct M z₃ h₃
  set w₄ := homographyAct M z₄ h₄
  have hlhs : crossRatio w₁ w₂ w₃ w₄ h14' h23' * (((w₁ - w₄) * (w₂ - w₃)) * ((z₁ - z₄) * (z₂ - z₃))) =
      (w₁ - w₃) * (w₂ - w₄) * ((z₁ - z₄) * (z₂ - z₃)) := by
    unfold crossRatio
    calc (w₁ - w₃) * (w₂ - w₄) * (↑h14'.unit⁻¹ * ↑h23'.unit⁻¹) *
          (((w₁ - w₄) * (w₂ - w₃)) * ((z₁ - z₄) * (z₂ - z₃)))
        = (w₁ - w₃) * (w₂ - w₄) * ((z₁ - z₄) * (z₂ - z₃)) *
          (((w₁ - w₄) * ↑h14'.unit⁻¹) * ((w₂ - w₃) * ↑h23'.unit⁻¹)) := by ring
      _ = (w₁ - w₃) * (w₂ - w₄) * ((z₁ - z₄) * (z₂ - z₃)) * (1 * 1) := by
          rw [mul_unit_inv_eq h14', mul_unit_inv_eq h23']
      _ = (w₁ - w₃) * (w₂ - w₄) * ((z₁ - z₄) * (z₂ - z₃)) := by ring
  have hrhs : crossRatio z₁ z₂ z₃ z₄ h14 h23 * (((w₁ - w₄) * (w₂ - w₃)) * ((z₁ - z₄) * (z₂ - z₃))) =
      (z₁ - z₃) * (z₂ - z₄) * ((w₁ - w₄) * (w₂ - w₃)) := by
    unfold crossRatio
    calc (z₁ - z₃) * (z₂ - z₄) * (↑h14.unit⁻¹ * ↑h23.unit⁻¹) *
          (((w₁ - w₄) * (w₂ - w₃)) * ((z₁ - z₄) * (z₂ - z₃)))
        = (z₁ - z₃) * (z₂ - z₄) * ((w₁ - w₄) * (w₂ - w₃)) *
          (((z₁ - z₄) * ↑h14.unit⁻¹) * ((z₂ - z₃) * ↑h23.unit⁻¹)) := by ring
      _ = (z₁ - z₃) * (z₂ - z₄) * ((w₁ - w₄) * (w₂ - w₃)) * (1 * 1) := by
          rw [mul_unit_inv_eq h14, mul_unit_inv_eq h23]
      _ = (z₁ - z₃) * (z₂ - z₄) * ((w₁ - w₄) * (w₂ - w₃)) := by ring
  rw [hlhs, hrhs]
  dsimp only [w₁, w₂, w₃, w₄]
  rw [homographyAct_sub M z₁ z₃ h₁ h₃, homographyAct_sub M z₂ z₄ h₂ h₄,
    homographyAct_sub M z₁ z₄ h₁ h₄, homographyAct_sub M z₂ z₃ h₂ h₃]
  ring

end RingHomography

/-! ### Section 2: Unique Osculating Homography and 3-Jet Obstruction over `K[ε]/(ε⁴)` -/

section JetRingSchwarzian

variable {K : Type} [Field K]

private lemma jetRing_mk_eq_iff (n : ℕ) (p q : Polynomial K) :
    (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))) p : JetRing K n) =
      Ideal.Quotient.mk _ q ↔ ∀ k < n, p.coeff k = q.coeff k := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h k hk
    have hsub := h k hk
    rw [Polynomial.coeff_sub] at hsub
    exact sub_eq_zero.mp hsub
  · intro h k hk
    rw [Polynomial.coeff_sub, h k hk, sub_self]

private lemma algebraMap_jetRing (n : ℕ) (c : K) :
    algebraMap K (JetRing K n) c = Ideal.Quotient.mk _ (Polynomial.C c) := rfl

private lemma jetRing_coeff0_ne_zero_of_isUnit (n : ℕ) (hn : 0 < n) (p : Polynomial K)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))) p : JetRing K n)) :
    p.coeff 0 ≠ 0 := by
  rcases hu with ⟨u, hu⟩
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : JetRing K n)
  have hmul : (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n} : Set (Polynomial K))) (p * q) :
      JetRing K n) = Ideal.Quotient.mk _ 1 := by
    rw [map_mul, ← hu, hq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rfl
  have h0 := (jetRing_mk_eq_iff n (p * q) 1).mp hmul 0 hn
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero] at h0
  intro hp0
  rw [hp0, zero_mul] at h0
  exact zero_ne_one h0

private lemma isUnit_linear_jet4 (c d : K) (hd : d ≠ 0) :
    IsUnit (algebraMap K (JetRing K 4) c * jetEps K 4 + algebraMap K (JetRing K 4) d) := by
  let r : K := c / d
  let invP : Polynomial K :=
    Polynomial.C d⁻¹ * (1 - Polynomial.C r * Polynomial.X +
      Polynomial.C (r ^ 2) * Polynomial.X ^ 2 - Polynomial.C (r ^ 3) * Polynomial.X ^ 3)
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ invP, ?_⟩
  rw [algebraMap_jetRing, algebraMap_jetRing, jetEps, ← map_mul, ← map_add, ← map_mul]
  change (Ideal.Quotient.mk _ _ : JetRing K 4) = Ideal.Quotient.mk _ 1
  rw [jetRing_mk_eq_iff]
  intro k hk
  interval_cases k <;>
    (simp only [invP, Polynomial.coeff_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
     simp [r, hd]
     try (field_simp [hd]; ring))

private lemma homographyAct_jet4_poly (M : Matrix.GeneralLinearGroup (Fin 2) K)
    (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
      (M.map (algebraMap K (JetRing K 4))).1 1 1)) :
    let a := M.1 0 0
    let b := M.1 0 1
    let c := M.1 1 0
    let d := M.1 1 1
    let detM := a * d - b * c
    d ≠ 0 ∧
    homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM =
      Ideal.Quotient.mk _
        (Polynomial.C (b / d) +
         Polynomial.C (detM / d ^ 2) * Polynomial.X +
         Polynomial.C (-c * detM / d ^ 3) * Polynomial.X ^ 2 +
         Polynomial.C (c ^ 2 * detM / d ^ 4) * Polynomial.X ^ 3) := by
  intro a b c d detM
  have hden_mk : (M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
      (M.map (algebraMap K (JetRing K 4))).1 1 1 =
      Ideal.Quotient.mk _ (Polynomial.C c * Polynomial.X + Polynomial.C d) := by
    change algebraMap K (JetRing K 4) c * jetEps K 4 + algebraMap K (JetRing K 4) d = _
    rw [algebraMap_jetRing, algebraMap_jetRing, jetEps, ← map_mul, ← map_add]
  have hd : d ≠ 0 := by
    rw [hden_mk] at hM
    have h0 := jetRing_coeff0_ne_zero_of_isUnit 4 (by decide) _ hM
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_X] using h0
  refine ⟨hd, ?_⟩
  apply eq_of_mul_isUnit hM
  rw [homographyAct_mul_denom]
  have hnum_mk : (M.map (algebraMap K (JetRing K 4))).1 0 0 * jetEps K 4 +
      (M.map (algebraMap K (JetRing K 4))).1 0 1 =
      Ideal.Quotient.mk _ (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
    change algebraMap K (JetRing K 4) a * jetEps K 4 + algebraMap K (JetRing K 4) b = _
    rw [algebraMap_jetRing, algebraMap_jetRing, jetEps, ← map_mul, ← map_add]
  rw [hnum_mk, hden_mk, ← map_mul]
  rw [jetRing_mk_eq_iff]
  intro k hk
  interval_cases k <;>
    simp [detM, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Finset.Nat.sum_antidiagonal_succ,
      Finset.sum_singleton] <;>
    field_simp <;> ring

private lemma osculating_homography_exists [CharZero K] (a₀ a₁ a₂ a₃ : K) (ha₁ : a₁ ≠ 0) :
    ∃ (M : Matrix.GeneralLinearGroup (Fin 2) K)
      (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
        (M.map (algebraMap K (JetRing K 4))).1 1 1)),
      jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
        jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃) := by
  let mat : Matrix (Fin 2) (Fin 2) K :=
    !![a₁ - a₀ * a₂ / (2 * a₁), a₀; -a₂ / (2 * a₁), 1]
  let M : Matrix.GeneralLinearGroup (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero mat (by
    have h : mat.det = a₁ := by
      simp only [mat, Matrix.det_fin_two_of]
      field_simp
      ring
    rw [h]; exact ha₁)
  have hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
      (M.map (algebraMap K (JetRing K 4))).1 1 1) := by
    change IsUnit (algebraMap K (JetRing K 4) (-a₂ / (2 * a₁)) * jetEps K 4 +
      algebraMap K (JetRing K 4) 1)
    exact isUnit_linear_jet4 (-a₂ / (2 * a₁)) 1 one_ne_zero
  refine ⟨M, hM, ?_⟩
  obtain ⟨_, hpoly⟩ := homographyAct_jet4_poly M hM
  rw [hpoly]
  change (Ideal.Quotient.mk _ _ : JetRing K 3) = Ideal.Quotient.mk _ _
  rw [jetRing_mk_eq_iff]
  intro k hk
  interval_cases k <;>
    (simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
     simp [M, mat]
     try (field_simp [ha₁]; ring))

private lemma osculating_homography_obstruction [CharZero K] (a₀ a₁ a₂ a₃ : K) (ha₁ : a₁ ≠ 0)
    (M : Matrix.GeneralLinearGroup (Fin 2) K)
    (hM : IsUnit ((M.map (algebraMap K (JetRing K 4))).1 1 0 * jetEps K 4 +
      (M.map (algebraMap K (JetRing K 4))).1 1 1))
    (hmatch : jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
      jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃)) :
    jet3Poly a₀ a₁ a₂ a₃ -
      homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM =
      algebraMap K (JetRing K 4) (a₁ / 6 * schwarzianJet a₁ a₂ a₃) * jetEps K 4 ^ 3 ∧
    ∃ (hMinv : IsUnit ((M⁻¹.map (algebraMap K (JetRing K 4))).1 1 0 * jet3Poly a₀ a₁ a₂ a₃ +
        (M⁻¹.map (algebraMap K (JetRing K 4))).1 1 1)),
      homographyAct (M⁻¹.map (algebraMap K (JetRing K 4))) (jet3Poly a₀ a₁ a₂ a₃) hMinv =
        jetEps K 4 + algebraMap K (JetRing K 4) (schwarzianJet a₁ a₂ a₃ / 6) * jetEps K 4 ^ 3 := by
  obtain ⟨hd, hpoly⟩ := homographyAct_jet4_poly M hM
  set a := M.1 0 0
  set b := M.1 0 1
  set c := M.1 1 0
  set d := M.1 1 1
  set detM := a * d - b * c
  have hmatch' := hmatch
  rw [hpoly] at hmatch'
  change (Ideal.Quotient.mk _ _ : JetRing K 3) = Ideal.Quotient.mk _ _ at hmatch'
  rw [jetRing_mk_eq_iff] at hmatch'
  have hc0 : b / d = a₀ := by
    have h0 := hmatch' 0 (by decide)
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] using h0
  have hc1 : detM / d ^ 2 = a₁ := by
    have h1 := hmatch' 1 (by decide)
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] using h1
  have hc2 : -c * detM / d ^ 3 = a₂ / 2 := by
    have h2 := hmatch' 2 (by decide)
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] using h2
  have hb_eq : b = a₀ * d := (div_eq_iff hd).mp hc0
  have hdet_eq : detM = a₁ * d ^ 2 := (div_eq_iff (pow_ne_zero 2 hd)).mp hc1
  have hdet_ne : detM ≠ 0 := by rw [hdet_eq]; exact mul_ne_zero ha₁ (pow_ne_zero 2 hd)
  have hc_eq : c = -(a₂ / (2 * a₁)) * d := by
    have h2' : -c * (a₁ * d ^ 2) / d ^ 3 = a₂ / 2 := by rw [← hdet_eq]; exact hc2
    have h2'' : -c * a₁ / d = a₂ / 2 := by
      have : -c * (a₁ * d ^ 2) / d ^ 3 = -c * a₁ / d := by field_simp
      rw [← this]; exact h2'
    field_simp [ha₁, hd] at h2'' ⊢
    linear_combination -h2''
  have ha_eq : a = (a₁ - a₀ * a₂ / (2 * a₁)) * d := by
    have h1 : a * d - b * c = a₁ * d ^ 2 := hdet_eq
    rw [hb_eq, hc_eq] at h1
    have h2 : (a - (a₁ - a₀ * a₂ / (2 * a₁)) * d) * d = 0 := by
      field_simp [ha₁] at h1 ⊢
      linear_combination d * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hd)
  constructor
  · rw [hpoly, jet3Poly, algebraMap_jetRing, jetEps, ← map_pow, ← map_mul, ← map_sub]
    rw [jetRing_mk_eq_iff]
    intro k hk
    interval_cases k <;>
      (simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]
       simp [schwarzianJet, hb_eq, hc_eq, hdet_eq]
       try (field_simp [ha₁, hd]; ring))
  · have hMinv_entries :
        M⁻¹.1 0 0 = d / detM ∧ M⁻¹.1 0 1 = -b / detM ∧
        M⁻¹.1 1 0 = -c / detM ∧ M⁻¹.1 1 1 = a / detM := by
      have hmul : M⁻¹.1 * M.1 = 1 := by
        change (M⁻¹ * M).1 = 1
        rw [inv_mul_cancel]
        rfl
      have h00 : M⁻¹.1 0 0 * a + M⁻¹.1 0 1 * c = 1 := by
        have := congr_fun (congr_fun hmul 0) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two, a, c] using this
      have h01 : M⁻¹.1 0 0 * b + M⁻¹.1 0 1 * d = 0 := by
        have := congr_fun (congr_fun hmul 0) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two, b, d] using this
      have h10 : M⁻¹.1 1 0 * a + M⁻¹.1 1 1 * c = 0 := by
        have := congr_fun (congr_fun hmul 1) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two, a, c] using this
      have h11 : M⁻¹.1 1 0 * b + M⁻¹.1 1 1 * d = 1 := by
        have := congr_fun (congr_fun hmul 1) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two, b, d] using this
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply eq_div_of_mul_eq hdet_ne
        dsimp only [detM]
        linear_combination d * h00 - c * h01
      · apply eq_div_of_mul_eq hdet_ne
        dsimp only [detM]
        linear_combination -b * h00 + a * h01
      · apply eq_div_of_mul_eq hdet_ne
        dsimp only [detM]
        linear_combination d * h10 - c * h11
      · apply eq_div_of_mul_eq hdet_ne
        dsimp only [detM]
        linear_combination -b * h10 + a * h11
    rcases hMinv_entries with ⟨hmi00, hmi01, hmi10, hmi11⟩
    let denP : Polynomial K :=
      Polynomial.C (-c / detM) *
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
          Polynomial.C (a₂ / 2) * Polynomial.X ^ 2 + Polynomial.C (a₃ / 6) * Polynomial.X ^ 3) +
      Polynomial.C (a / detM)
    have hden_eq : (M⁻¹.map (algebraMap K (JetRing K 4))).1 1 0 * jet3Poly a₀ a₁ a₂ a₃ +
        (M⁻¹.map (algebraMap K (JetRing K 4))).1 1 1 = Ideal.Quotient.mk _ denP := by
      change algebraMap K (JetRing K 4) (M⁻¹.1 1 0) * jet3Poly a₀ a₁ a₂ a₃ +
        algebraMap K (JetRing K 4) (M⁻¹.1 1 1) = _
      rw [hmi10, hmi11, algebraMap_jetRing, algebraMap_jetRing, jet3Poly, ← map_mul, ← map_add]
    have hden_c0 : denP.coeff 0 = 1 / d := by
      simp only [denP, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_zero, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte,
        mul_zero, add_zero]
      rw [ha_eq, hc_eq, hdet_eq]
      field_simp [ha₁, hd]
      ring
    have hMinv : IsUnit ((M⁻¹.map (algebraMap K (JetRing K 4))).1 1 0 * jet3Poly a₀ a₁ a₂ a₃ +
        (M⁻¹.map (algebraMap K (JetRing K 4))).1 1 1) := by
      rw [hden_eq]
      let p1 : K := denP.coeff 1
      let p2 : K := denP.coeff 2
      let p3 : K := denP.coeff 3
      let t1 : K := d * p1
      let t2 : K := d * p2
      let t3 : K := d * p3
      let invQ : Polynomial K :=
        Polynomial.C d * (1 - Polynomial.C t1 * Polynomial.X +
          Polynomial.C (t1 ^ 2 - t2) * Polynomial.X ^ 2 +
          Polynomial.C (-t1 ^ 3 + 2 * t1 * t2 - t3) * Polynomial.X ^ 3)
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ invQ, ?_⟩
      rw [← map_mul]
      change (Ideal.Quotient.mk _ _ : JetRing K 4) = Ideal.Quotient.mk _ 1
      rw [jetRing_mk_eq_iff]
      intro k hk
      interval_cases k <;>
        simp only [invQ, t1, t2, t3, p1, p2, p3, Polynomial.coeff_mul, Polynomial.coeff_add,
          Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
          Polynomial.coeff_one, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          hden_c0] <;>
        norm_num <;> field_simp [hd] <;> ring
    refine ⟨hMinv, ?_⟩
    apply eq_of_mul_isUnit hMinv
    rw [homographyAct_mul_denom]
    have hnum_eq : (M⁻¹.map (algebraMap K (JetRing K 4))).1 0 0 * jet3Poly a₀ a₁ a₂ a₃ +
        (M⁻¹.map (algebraMap K (JetRing K 4))).1 0 1 =
        Ideal.Quotient.mk _ (Polynomial.C (d / detM) *
          (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X +
            Polynomial.C (a₂ / 2) * Polynomial.X ^ 2 + Polynomial.C (a₃ / 6) * Polynomial.X ^ 3) +
          Polynomial.C (-b / detM)) := by
      change algebraMap K (JetRing K 4) (M⁻¹.1 0 0) * jet3Poly a₀ a₁ a₂ a₃ +
        algebraMap K (JetRing K 4) (M⁻¹.1 0 1) = _
      rw [hmi00, hmi01, algebraMap_jetRing, algebraMap_jetRing, jet3Poly, ← map_mul, ← map_add]
    rw [hnum_eq, hden_eq, jetEps, algebraMap_jetRing, ← map_pow, ← map_mul, ← map_add, ← map_mul]
    rw [jetRing_mk_eq_iff]
    intro k hk
    interval_cases k <;>
      simp [denP, schwarzianJet, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, Finset.Nat.sum_antidiagonal_succ,
        Finset.sum_singleton, ha_eq, hb_eq, hc_eq, hdet_eq] <;>
      field_simp [ha₁, hd] <;> ring

end JetRingSchwarzian

/-! ### Section 3: Infinitesimal Cross-Ratio Distortion in `PowerSeries K` -/

section PowerSeriesCrossRatio

variable {K : Type} [Field K]

private lemma rescale_sub_eq_mul_divDiff (f : PowerSeries K) (u v : K) :
    PowerSeries.rescale u f - PowerSeries.rescale v f =
      (PowerSeries.C (u - v) * PowerSeries.X) * divDiff f u v := by
  ext n
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  | succ n =>
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp only [divDiff, PowerSeries.coeff_mk]
    have hgeom : (∑ k ∈ Finset.range (n + 1), u ^ k * v ^ (n - k)) * (u - v) =
        u ^ (n + 1) - v ^ (n + 1) := geom_sum₂_mul u v (n + 1)
    calc u ^ (n + 1) * f.coeff (n + 1) - v ^ (n + 1) * f.coeff (n + 1)
        = (u ^ (n + 1) - v ^ (n + 1)) * f.coeff (n + 1) := by ring
      _ = ((∑ k ∈ Finset.range (n + 1), u ^ k * v ^ (n - k)) * (u - v)) * f.coeff (n + 1) := by
          rw [hgeom]
      _ = (u - v) * (f.coeff (n + 1) * ∑ k ∈ Finset.range (n + 1), u ^ k * v ^ (n - k)) := by
          ring

private lemma divDiff_coeff0 (f : PowerSeries K) (u v : K) :
    (divDiff f u v).coeff 0 = f.coeff 1 := by
  simp [divDiff]

private lemma divDiff_coeff1 (f : PowerSeries K) (u v : K) :
    (divDiff f u v).coeff 1 = f.coeff 2 * (u + v) := by
  simp only [divDiff, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private lemma divDiff_coeff2 (f : PowerSeries K) (u v : K) :
    (divDiff f u v).coeff 2 = f.coeff 3 * (u ^ 2 + u * v + v ^ 2) := by
  simp only [divDiff, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private lemma crossRatio_powerSeries [CharZero K] (f : PowerSeries K) (u₁ u₂ u₃ u₄ : K)
    (hf1 : f.coeff 1 ≠ 0) :
    ∃ (hD : IsUnit (divDiff f u₁ u₄ * divDiff f u₂ u₃)),
      let R := (divDiff f u₁ u₃ * divDiff f u₂ u₄) * ↑hD.unit⁻¹
      R.coeff 0 = 1 ∧ R.coeff 1 = 0 ∧
      R.coeff 2 = ((u₁ - u₂) * (u₃ - u₄) / 6) *
        schwarzianJet (f.coeff 1) (2 * f.coeff 2) (6 * f.coeff 3) := by
  set N : PowerSeries K := divDiff f u₁ u₃ * divDiff f u₂ u₄
  set D : PowerSeries K := divDiff f u₁ u₄ * divDiff f u₂ u₃
  have hD0 : D.coeff 0 = f.coeff 1 ^ 2 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      divDiff_coeff0, divDiff_coeff0, sq]
  have hN0 : N.coeff 0 = f.coeff 1 ^ 2 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      divDiff_coeff0, divDiff_coeff0, sq]
  have hD0_ne : D.coeff 0 ≠ 0 := by rw [hD0]; exact pow_ne_zero 2 hf1
  have hD : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    exact hD0_ne.isUnit
  refine ⟨hD, ?_⟩
  set R : PowerSeries K := N * ↑hD.unit⁻¹
  have hRD : R * D = N := by
    dsimp only [R]
    rw [mul_assoc, mul_comm (↑hD.unit⁻¹ : PowerSeries K), mul_unit_inv_eq hD, mul_one]
  have hN1 : N.coeff 1 = f.coeff 1 * f.coeff 2 * (u₁ + u₂ + u₃ + u₄) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp only [Nat.zero_add, divDiff_coeff0, divDiff_coeff1]
    ring
  have hD1 : D.coeff 1 = f.coeff 1 * f.coeff 2 * (u₁ + u₂ + u₃ + u₄) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp only [Nat.zero_add, divDiff_coeff0, divDiff_coeff1]
    ring
  have hR0 : R.coeff 0 = 1 := by
    have h0 := congr_arg (fun p : PowerSeries K => p.coeff 0) hRD
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hD0, hN0] at h0
    exact (mul_left_cancel₀ (pow_ne_zero 2 hf1)) (by rw [mul_comm, h0, mul_one])
  have hR1 : R.coeff 1 = 0 := by
    have h1 := congr_arg (fun p : PowerSeries K => p.coeff 1) hRD
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton] at h1
    simp only [Nat.zero_add, hR0, one_mul, hD1, hN1] at h1
    have h1' : R.coeff 1 * D.coeff 0 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h1').resolve_right hD0_ne
  have hR2 : R.coeff 2 = ((u₁ - u₂) * (u₃ - u₄) / 6) *
      schwarzianJet (f.coeff 1) (2 * f.coeff 2) (6 * f.coeff 3) := by
    have h2 := congr_arg (fun p : PowerSeries K => p.coeff 2) hRD
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h2
    simp only [Nat.reduceAdd, hR0, hR1, one_mul, zero_mul, zero_add] at h2
    have hN2 : N.coeff 2 =
        f.coeff 1 * f.coeff 3 * (u₁ ^ 2 + u₁ * u₃ + u₃ ^ 2 + u₂ ^ 2 + u₂ * u₄ + u₄ ^ 2) +
        f.coeff 2 ^ 2 * (u₁ + u₃) * (u₂ + u₄) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [Nat.zero_add, Nat.reduceAdd, divDiff_coeff0, divDiff_coeff1, divDiff_coeff2]
      ring
    have hD2 : D.coeff 2 =
        f.coeff 1 * f.coeff 3 * (u₁ ^ 2 + u₁ * u₄ + u₄ ^ 2 + u₂ ^ 2 + u₂ * u₃ + u₃ ^ 2) +
        f.coeff 2 ^ 2 * (u₁ + u₄) * (u₂ + u₃) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [Nat.zero_add, Nat.reduceAdd, divDiff_coeff0, divDiff_coeff1, divDiff_coeff2]
      ring
    have hR2mul : R.coeff 2 * f.coeff 1 ^ 2 = N.coeff 2 - D.coeff 2 := by
      rw [← hD0]
      linear_combination h2
    apply eq_of_mul_isUnit (pow_ne_zero 2 hf1).isUnit
    rw [hR2mul, hN2, hD2, schwarzianJet]
    field_simp [hf1]
    ring
  exact ⟨hR0, hR1, hR2⟩

end PowerSeriesCrossRatio

/-! ### Section 4: Differential-Algebraic `GL₂`-Invariance and `SL₂` Projective Connection -/

section DifferentialAlgebra

private lemma two_ne_zero_F (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  intro h
  apply h2
  apply (algebraMap K F).injective
  rw [map_ofNat, map_zero]
  exact h

variable {K F : Type} [Field K] [Field F] [Algebra K F]

private lemma deriv_two (D : Derivation K F F) : D (2 : F) = 0 := by
  rw [show (2 : F) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]

private lemma deriv_div (D : Derivation K F F) (x y : F) (hy : y ≠ 0) :
    D (x / y) = (D x * y - x * D y) / y ^ 2 := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [smul_eq_mul] at h
  have h' : D (x / y) * y = D x - x / y * D y := by linear_combination -h
  field_simp [hy] at h' ⊢
  linear_combination h'

private lemma deriv_pow2 (D : Derivation K F F) (y : F) :
    D (y ^ 2) = 2 * y * D y := by
  rw [sq, D.leibniz]
  simp only [smul_eq_mul]
  ring

private lemma deriv_pow3 (D : Derivation K F F) (y : F) :
    D (y ^ 3) = 3 * y ^ 2 * D y := by
  rw [pow_succ, D.leibniz, deriv_pow2]
  simp only [smul_eq_mul]
  ring

private lemma schwarzianDeriv_gl2 [CharZero K] (D : Derivation K F F) (f a b c d : F)
    (hdf : D f ≠ 0) (ha : D a = 0) (hb : D b = 0) (hc : D c = 0) (hd : D d = 0)
    (hdet : a * d - b * c ≠ 0) (hden : c * f + d ≠ 0) :
    D ((a * f + b) / (c * f + d)) ≠ 0 ∧
    schwarzianDeriv D ((a * f + b) / (c * f + d)) = schwarzianDeriv D f := by
  set g : F := (a * f + b) / (c * f + d)
  set Δ : F := a * d - b * c
  set den : F := c * f + d
  have hDnum : D (a * f + b) = a * D f := by
    rw [map_add, D.leibniz, ha, hb]
    simp [smul_eq_mul]
  have hDden : D den = c * D f := by
    dsimp only [den]
    rw [map_add, D.leibniz, hc, hd]
    simp [smul_eq_mul]
  have hDg : D g = Δ * D f / den ^ 2 := by
    dsimp only [g]
    rw [deriv_div D (a * f + b) den hden, hDnum, hDden]
    dsimp only [Δ, den]
    ring
  have hDg_ne : D g ≠ 0 := by
    rw [hDg]
    exact div_ne_zero (mul_ne_zero hdet hdf) (pow_ne_zero 2 hden)
  have hDΔ : D Δ = 0 := by
    dsimp only [Δ]
    rw [map_sub, D.leibniz, D.leibniz, ha, hb, hc, hd]
    simp [smul_eq_mul]
  have hD2g : D (D g) = Δ * (D (D f) * den - 2 * c * D f ^ 2) / den ^ 3 := by
    rw [hDg, deriv_div D (Δ * D f) (den ^ 2) (pow_ne_zero 2 hden),
      D.leibniz Δ (D f), hDΔ, deriv_pow2 D den, hDden]
    simp only [smul_eq_mul]
    field_simp [hden]
    ring
  have hD3g : D (D (D g)) =
      Δ * (D (D (D f)) * den ^ 2 - 6 * c * D f * D (D f) * den + 6 * c ^ 2 * D f ^ 3) /
        den ^ 4 := by
    have hD2c : D (2 * c) = 0 := by
      rw [D.leibniz, deriv_two D, hc]
      simp [smul_eq_mul]
    rw [hD2g, deriv_div D (Δ * (D (D f) * den - 2 * c * D f ^ 2)) (den ^ 3) (pow_ne_zero 3 hden),
      D.leibniz Δ _, hDΔ, map_sub, D.leibniz (D (D f)) den, hDden,
      D.leibniz (2 * c) (D f ^ 2), deriv_pow2 D (D f), deriv_pow3 D den, hDden, hD2c]
    simp only [smul_eq_mul]
    field_simp [hden]
    ring
  refine ⟨hDg_ne, ?_⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero_F K F
  unfold schwarzianDeriv
  rw [hD3g, hD2g, hDg]
  field_simp [hdet, hdf, hden, h2]
  ring

private lemma schwarzianDeriv_of_hill [CharZero K] (D : Derivation K F F) (u₁ u₂ q : F)
    (h1 : D (D u₁) + (q / 2) * u₁ = 0)
    (h2 : D (D u₂) + (q / 2) * u₂ = 0)
    (hu₂ : u₂ ≠ 0) (hW : u₁ * D u₂ - u₂ * D u₁ ≠ 0) :
    D (u₁ / u₂) ≠ 0 ∧ schwarzianDeriv D (u₁ / u₂) = q := by
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_F K F
  set W : F := u₁ * D u₂ - u₂ * D u₁
  have hD2u₁ : D (D u₁) = -(q / 2) * u₁ := by linear_combination h1
  have hD2u₂ : D (D u₂) = -(q / 2) * u₂ := by linear_combination h2
  have hDW : D W = 0 := by
    dsimp only [W]
    rw [map_sub, D.leibniz, D.leibniz, hD2u₁, hD2u₂]
    simp only [smul_eq_mul]
    ring
  have hDf : D (u₁ / u₂) = -W / u₂ ^ 2 := by
    rw [deriv_div D u₁ u₂ hu₂]
    dsimp only [W]
    ring
  have hDf_ne : D (u₁ / u₂) ≠ 0 := by
    rw [hDf]
    exact div_ne_zero (neg_ne_zero.mpr hW) (pow_ne_zero 2 hu₂)
  have hD2f : D (D (u₁ / u₂)) = 2 * W * D u₂ / u₂ ^ 3 := by
    rw [hDf, deriv_div D (-W) (u₂ ^ 2) (pow_ne_zero 2 hu₂), map_neg, hDW, deriv_pow2 D u₂]
    field_simp [hu₂]
    ring
  have hD3f : D (D (D (u₁ / u₂))) =
      2 * W * (-(q / 2) * u₂ ^ 2 - 3 * D u₂ ^ 2) / u₂ ^ 4 := by
    have hD2W : D (2 * W) = 0 := by
      rw [D.leibniz, deriv_two D, hDW]
      simp [smul_eq_mul]
    rw [hD2f, deriv_div D (2 * W * D u₂) (u₂ ^ 3) (pow_ne_zero 3 hu₂),
      D.leibniz (2 * W) (D u₂), hD2W, hD2u₂, deriv_pow3 D u₂]
    simp only [smul_eq_mul]
    field_simp [hu₂, h2ne]
    ring
  refine ⟨hDf_ne, ?_⟩
  unfold schwarzianDeriv
  rw [hD3f, hD2f, hDf]
  field_simp [hW, hu₂, h2ne]
  ring

private lemma hill_of_schwarzianDeriv [CharZero K] (D : Derivation K F F) (f w : F)
    (hdf : D f ≠ 0) (hw : w ^ 2 = (D f)⁻¹) :
    let u₁ := f * w
    let u₂ := w
    u₂ ≠ 0 ∧ u₁ / u₂ = f ∧ u₁ * D u₂ - u₂ * D u₁ = -1 ∧
    D (D u₁) + (schwarzianDeriv D f / 2) * u₁ = 0 ∧
    D (D u₂) + (schwarzianDeriv D f / 2) * u₂ = 0 := by
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_F K F
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hw
    exact inv_ne_zero hdf hw.symm
  have hw2df : w ^ 2 * D f = 1 := by
    rw [hw, inv_mul_cancel₀ hdf]
  have hDw : D w = -(w * D (D f)) / (2 * D f) := by
    have h := congr_arg D hw2df
    rw [D.leibniz, deriv_pow2 D w, Derivation.map_one_eq_zero] at h
    simp only [smul_eq_mul] at h
    have h' : 2 * w * D f * D w = -w ^ 2 * D (D f) := by linear_combination h
    have h'' : 2 * D f * D w = -w * D (D f) := by
      apply mul_left_cancel₀ hw_ne
      linear_combination h'
    field_simp [h2ne, hdf]
    linear_combination h''
  have hD2w : D (D w) = -(schwarzianDeriv D f / 2) * w := by
    have hD2df : D (2 * D f) = 2 * D (D f) := by
      rw [D.leibniz, deriv_two D]
      simp [smul_eq_mul]
    rw [hDw, deriv_div D (-(w * D (D f))) (2 * D f) (mul_ne_zero h2ne hdf),
      map_neg, D.leibniz w (D (D f)), hDw, hD2df, schwarzianDeriv]
    simp only [smul_eq_mul]
    field_simp [h2ne, hdf]
    ring
  refine ⟨hw_ne, mul_div_cancel_right₀ f hw_ne, ?_, ?_, ?_⟩
  · rw [D.leibniz f w]
    simp only [smul_eq_mul]
    have : f * w * D w - w * (f * D w + w * D f) = -(w ^ 2 * D f) := by ring
    rw [this, hw2df]
  · rw [D.leibniz f w]
    simp only [smul_eq_mul]
    rw [map_add, D.leibniz f (D w), D.leibniz w (D f), hD2w, hDw]
    simp only [smul_eq_mul]
    field_simp [h2ne, hdf]
    ring
  · rw [hD2w]
    ring

end DifferentialAlgebra

end OMA.P_mo_279043

/-! ### Section 5: Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_279043.main := by
  open OMA.S_mo_279043 OMA.P_mo_279043 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ M₁ M₂ z h₂ h₁ h₁₂
    exact homographyAct_comp M₁ M₂ z h₂ h₁ h₁₂
  · intro R _ M z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄ h14 h23
    exact crossRatio_homography M z₁ z₂ z₃ z₄ h₁ h₂ h₃ h₄ h14 h23
  · intro K _ _ a₀ a₁ a₂ a₃ ha₁
    refine ⟨osculating_homography_exists a₀ a₁ a₂ a₃ ha₁,
      fun M hM hmatch => osculating_homography_obstruction a₀ a₁ a₂ a₃ ha₁ M hM hmatch, ?_⟩
    constructor
    · rintro ⟨M, hM, hEq⟩
      have hmatch : jetTrunc43 K (homographyAct (M.map (algebraMap K (JetRing K 4))) (jetEps K 4) hM) =
          jetTrunc43 K (jet3Poly a₀ a₁ a₂ a₃) := congr_arg (jetTrunc43 K) hEq
      have hobs := (osculating_homography_obstruction a₀ a₁ a₂ a₃ ha₁ M hM hmatch).1
      rw [hEq, sub_self] at hobs
      have h0 : (Ideal.Quotient.mk _ (0 : Polynomial K) : JetRing K 4) =
          Ideal.Quotient.mk _ (Polynomial.C (a₁ / 6 * schwarzianJet a₁ a₂ a₃) * Polynomial.X ^ 3) := by
        simpa [algebraMap_jetRing, jetEps, ← map_pow, ← map_mul] using hobs
      have hc3 := (jetRing_mk_eq_iff 4 _ _).mp h0 3 (by decide)
      simp only [Polynomial.coeff_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_true, mul_one] at hc3
      have h6 : (6 : K) ≠ 0 := by norm_num
      have hne : a₁ / 6 ≠ 0 := div_ne_zero ha₁ h6
      exact (mul_eq_zero.mp hc3.symm).resolve_left hne
    · intro hS
      obtain ⟨M, hM, hmatch⟩ := osculating_homography_exists a₀ a₁ a₂ a₃ ha₁
      have hobs := (osculating_homography_obstruction a₀ a₁ a₂ a₃ ha₁ M hM hmatch).1
      rw [hS, mul_zero, map_zero, zero_mul] at hobs
      exact ⟨M, hM, (sub_eq_zero.mp hobs).symm⟩
  · intro K _ _ f u₁ u₂ u₃ u₄ hf1
    exact ⟨fun u v => rescale_sub_eq_mul_divDiff f u v,
      crossRatio_powerSeries f u₁ u₂ u₃ u₄ hf1⟩
  · intro K F _ _ _ _ D
    exact ⟨fun f a b c d hdf ha hb hc hd hdet hden =>
        schwarzianDeriv_gl2 D f a b c d hdf ha hb hc hd hdet hden,
      fun u₁ u₂ q h1 h2 hu₂ hW =>
        schwarzianDeriv_of_hill D u₁ u₂ q h1 h2 hu₂ hW,
      fun f w hdf hw =>
        hill_of_schwarzianDeriv D f w hdf hw⟩
