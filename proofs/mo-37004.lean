import OMAStatements.S_mo_37004
import Mathlib

/-!
Disproof of the statement for MathOverflow 37004.

There is a ring homomorphism psi from B to the Laurent series over the complex numbers with
x to 1/(1 - X^3), y to X/(1 - X^3), s to 1/X. Composed with the natural map from A to B it
factors through the power series ring (thetaA below). A monic equation for s over A would
therefore make 1/X integral over the power series ring, which is integrally closed in its
fraction field, the Laurent series; then X would be a unit of the power series ring.
-/

namespace OMA.P_mo_37004

open MvPolynomial
open OMA.S_mo_37004

/-- The power series `1 / (1 - X^3)`. -/
noncomputable def u : PowerSeries ℂ := (1 - PowerSeries.X ^ 3)⁻¹

lemma hu : (1 - PowerSeries.X ^ 3) * u = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The image of the power series variable in the Laurent series. -/
noncomputable def T : LaurentSeries ℂ := algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) PowerSeries.X

/-- The image of `1 / (1 - X^3)` in the Laurent series. -/
noncomputable def U : LaurentSeries ℂ := algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) u

lemma T_ne : T ≠ 0 := by
  unfold T
  intro h
  have h0 : algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) PowerSeries.X
      = algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) 0 := by rw [h, map_zero]
  exact PowerSeries.X_ne_zero (IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ) h0)

lemma hU : (1 - T ^ 3) * U = 1 := by
  have h1 : algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) ((1 - PowerSeries.X ^ 3) * u) = 1 := by
    rw [hu, map_one]
  rw [map_mul, map_sub, map_one, map_pow] at h1
  exact h1

lemma rel1 : U - T * U * T⁻¹ = 0 := by
  have hT := T_ne
  field_simp
  ring

lemma rel2 : T * U - T⁻¹ ^ 2 * (U - 1) = 0 := by
  have hT := T_ne
  have h2 : U - 1 = T ^ 3 * U := by linear_combination hU
  rw [h2]
  field_simp
  ring

/-- The images of `x`, `y`, `s` in the Laurent series. -/
noncomputable def vB : Fin 3 → LaurentSeries ℂ := ![U, T * U, T⁻¹]

/-- The ring homomorphism from `ℂ[x, y, s]` to the Laurent series. -/
noncomputable def gB : MvPolynomial (Fin 3) ℂ →+* LaurentSeries ℂ :=
  eval₂Hom (algebraMap ℂ (LaurentSeries ℂ)) vB

lemma gB_ker : ∀ a ∈ Ideal.span {(X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ),
    X 1 - X 2 ^ 2 * (X 0 - 1)}, gB a = 0 := by
  have key : Ideal.span {(X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ),
      X 1 - X 2 ^ 2 * (X 0 - 1)} ≤ RingHom.ker gB := by
    rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · simp only [SetLike.mem_coe, RingHom.mem_ker, gB, vB, map_sub, map_mul, coe_eval₂Hom,
        eval₂_X]
      exact rel1
    · simp only [SetLike.mem_coe, RingHom.mem_ker, gB, vB, map_sub, map_mul, map_pow, map_one,
        coe_eval₂Hom, eval₂_X]
      exact rel2
  intro a ha
  exact key ha

/-- The ring homomorphism from `B` to the Laurent series: `x ↦ 1/(1 - X^3)`, `y ↦ X/(1 - X^3)`,
`s ↦ 1/X`. -/
noncomputable def ψ : B →+* LaurentSeries ℂ := Ideal.Quotient.lift _ gB gB_ker

/-- The ring homomorphism from `ℂ[x, y]` to the power series. -/
noncomputable def θ : MvPolynomial (Fin 2) ℂ →+* PowerSeries ℂ :=
  eval₂Hom (algebraMap ℂ (PowerSeries ℂ)) ![u, PowerSeries.X * u]

lemma θ_ker : ∀ a ∈ Ideal.span {(X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ)},
    θ a = 0 := by
  have key : Ideal.span {(X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ)}
      ≤ RingHom.ker θ := by
    rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_singleton_iff] at ha
    subst ha
    simp only [SetLike.mem_coe, RingHom.mem_ker, θ, map_sub, map_mul, map_pow, map_one,
      coe_eval₂Hom, eval₂_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-u ^ 2) * hu
  intro a ha
  exact key ha

/-- The ring homomorphism from `A` to the power series: `x ↦ 1/(1 - X^3)`, `y ↦ X/(1 - X^3)`. -/
noncomputable def θA : A →+* PowerSeries ℂ := Ideal.Quotient.lift _ θ θ_ker


lemma θA_mk (p : MvPolynomial (Fin 2) ℂ) : θA (Ideal.Quotient.mk _ p) = θ p := rfl

lemma ψ_mk (p : MvPolynomial (Fin 3) ℂ) : ψ (Ideal.Quotient.mk _ p) = gB p := rfl

lemma comp_eq (φ : A →ₐ[ℂ] B)
    (hx : φ (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0))
    (hy : φ (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1)) :
    (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp θA = ψ.comp (φ : A →+* B) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    have h1 : (Ideal.Quotient.mk _ (C r) : A) = algebraMap ℂ A r := rfl
    have h2 : (algebraMap ℂ B r : B) = Ideal.Quotient.mk _ (C r) := rfl
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [θA_mk, h1, φ.commutes, h2, ψ_mk]
    simp only [θ, gB, coe_eval₂Hom, eval₂_C]
    rfl
  · intro i
    fin_cases i
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      erw [hx]
      rw [θA_mk, ψ_mk]
      simp only [θ, gB, vB, coe_eval₂Hom, eval₂_X]
      rfl
    · simp only [RingHom.comp_apply, RingHom.coe_coe]
      erw [hy]
      rw [θA_mk, ψ_mk]
      simp only [θ, gB, vB, coe_eval₂Hom, eval₂_X]
      change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (PowerSeries.X * u) = T * U
      rw [map_mul]
      rfl

lemma alg_rel {R : Type} [CommRing R] (x y s : R) (e1 : x - y * s = 0)
    (e2 : y - s ^ 2 * (x - 1) = 0) : y ^ 3 - x ^ 2 * (x - 1) = 0 := by
  linear_combination y ^ 2 * e2 - (y * s + x) * (x - 1) * e1

/-- The images of `x` and `y` in `B`. -/
noncomputable def wB : Fin 2 → B := ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)]

lemma curve_in_B : (aeval wB) (X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ) = 0 := by
  have e1 : (Ideal.Quotient.mk (Ideal.span {(X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ),
      X 1 - X 2 ^ 2 * (X 0 - 1)}) (X 0 - X 1 * X 2) : B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have e2 : (Ideal.Quotient.mk (Ideal.span {(X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ),
      X 1 - X 2 ^ 2 * (X 0 - 1)}) (X 1 - X 2 ^ 2 * (X 0 - 1)) : B) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  simp only [map_sub, map_mul, map_pow, map_one] at e1 e2
  simp only [map_sub, map_mul, map_pow, map_one, aeval_X, wB]
  exact alg_rel _ _ _ e1 e2

lemma wB_ker : ∀ a ∈ Ideal.span {(X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ)},
    (aeval wB : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] B) a = 0 := by
  have key : Ideal.span {(X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ)}
      ≤ RingHom.ker (aeval wB : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] B) := by
    rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_singleton_iff] at ha
    subst ha
    exact curve_in_B
  intro a ha
  exact key ha

/-- The natural map from `A` to `B`. -/
noncomputable def φ0 : A →ₐ[ℂ] B := Ideal.Quotient.liftₐ _ (aeval wB) wB_ker

lemma φ0_x : φ0 (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0) := by
  change (aeval wB) (X 0 : MvPolynomial (Fin 2) ℂ) = _
  rw [aeval_X]
  rfl

lemma φ0_y : φ0 (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1) := by
  change (aeval wB) (X 1 : MvPolynomial (Fin 2) ℂ) = _
  rw [aeval_X]
  rfl

lemma ψ_s : ψ (Ideal.Quotient.mk _ (X 2)) = T⁻¹ := by
  rw [ψ_mk]
  simp only [gB, vB, coe_eval₂Hom, eval₂_X]
  rfl

lemma not_integral : ¬ IsIntegral (PowerSeries ℂ) (T⁻¹ : LaurentSeries ℂ) := by
  intro hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h1 : algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (PowerSeries.X * y)
      = algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) 1 := by
    rw [map_mul, hy, map_one]
    exact mul_inv_cancel₀ T_ne
  have h2 := IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ) h1
  have h3 := congrArg PowerSeries.constantCoeff h2
  simp at h3

end OMA.P_mo_37004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37004.main) := by
  intro h
  obtain ⟨p, hp, hp0⟩ := h OMA.P_mo_37004.φ0 OMA.P_mo_37004.φ0_x OMA.P_mo_37004.φ0_y
  apply OMA.P_mo_37004.not_integral
  refine ⟨p.map OMA.P_mo_37004.θA, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, OMA.P_mo_37004.comp_eq _ OMA.P_mo_37004.φ0_x OMA.P_mo_37004.φ0_y]
  have h4 := congrArg OMA.P_mo_37004.ψ hp0
  rw [Polynomial.hom_eval₂, map_zero, OMA.P_mo_37004.ψ_s] at h4
  exact h4
