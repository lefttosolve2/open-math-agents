import OMAStatements.S_mo_475797
import Mathlib

/-!
Part 1 and 2 are explicit `2 × 2` computations and field identities.
Part 3: conjugating `f(σ(λ))` gives a Laurent polynomial in `λ` again, and a
Laurent polynomial `a λ⁻¹ + b + c λ` vanishing on `ℂ*` has zero coefficients
(evaluate at `1, -1, 2`); the matrix statement is the same entry by entry,
since `J conj(M) J⁻¹ = [[conj d, -conj c], [-conj b, conj a]]`.
Part 4: the coefficient of `λ⁻²` of the two identities is extracted by Lagrange
interpolation at `1, -1, 2, -2, 3`, and then Part 1 applies to the residues.
-/

open OMA.S_mo_475797 in
theorem OMA.solution : type_of% @OMA.S_mo_475797.main := by
  have e22 : ∀ a b c d a' b' c' d' : ℂ, a = a' → b = b' → c = c' → d = d' →
      !![a, b; c, d] = !![a', b'; c', d'] := by
    intro a b c d a' b' c' d' h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have coef : ∀ a b c : ℂ, (∀ lam : ℂ, lam ≠ 0 → a * lam⁻¹ + b + c * lam = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    have h1 := h 1 one_ne_zero
    have h2 := h (-1) (neg_ne_zero.mpr one_ne_zero)
    have h3 := h 2 two_ne_zero
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h1 - (1 / 3) * h2 - (2 / 3) * h3
    · linear_combination (1 / 2) * h1 + (1 / 2) * h2
    · linear_combination (2 / 3) * h3 - (1 / 2) * h1 - (1 / 6) * h2
  have ha1 : ∀ lam : ℂ, starRingEnd ℂ (antipodal lam) = -lam⁻¹ := by
    intro lam
    unfold antipodal
    simp only [map_neg, map_inv₀, Complex.conj_conj]
  have ha2 : ∀ lam : ℂ, starRingEnd ℂ ((antipodal lam)⁻¹) = -lam := by
    intro lam
    rw [map_inv₀, ha1, inv_neg, inv_inv]
  have hev : ∀ (f : SimpleLaurent) (lam : ℂ), starRingEnd ℂ (f.eval (antipodal lam)) =
      starRingEnd ℂ f.cNeg1 * (-lam) + starRingEnd ℂ f.c0 + starRingEnd ℂ f.c1 * (-lam⁻¹) := by
    intro f lam
    unfold SimpleLaurent.eval
    rw [map_add, map_add, map_mul, map_mul, ha1, ha2]
  have hJ : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, JMat * conjMatrix M * JMatInv =
      !![starRingEnd ℂ (M 1 1), -starRingEnd ℂ (M 1 0);
         -starRingEnd ℂ (M 0 1), starRingEnd ℂ (M 0 0)] := by
    intro M
    have e1 : conjMatrix M = !![starRingEnd ℂ (M 0 0), starRingEnd ℂ (M 0 1);
        starRingEnd ℂ (M 1 0), starRingEnd ℂ (M 1 1)] := by
      unfold conjMatrix
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [e1]
    unfold JMat JMatInv
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    refine e22 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> ring
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro α β γ δ B C
    refine ⟨⟨?_, ?_, ?_⟩, fun hα => ?_⟩
    · unfold diagSl2
      rw [Matrix.det_fin_two_of]
      ring
    · unfold sl2Matrix
      rw [Matrix.det_fin_two_of]
      ring
    · have hs : diagSl2 α + sl2Matrix β γ δ = !![α + β, 0 + γ; 0 + δ, -α + -β] := by
        unfold diagSl2 sl2Matrix
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [hs, Matrix.det_fin_two_of]
      ring
    · have h2α : (2 * α) ≠ 0 := mul_ne_zero two_ne_zero hα
      have h4α : (4 * α ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
      constructor
      · rintro ⟨h1, h2⟩
        have hβ : 2 * α * β = C ^ 2 - B ^ 2 - α ^ 2 := by linear_combination h2 - h1
        refine ⟨?_, ?_⟩
        · rw [eq_div_iff h2α]
          linear_combination hβ
        · rw [eq_div_iff h4α]
          linear_combination (4 * α ^ 2) * h1 - (2 * α * β + (C ^ 2 - B ^ 2 - α ^ 2)) * hβ
      · rintro ⟨h1, h2⟩
        rw [eq_div_iff h2α] at h1
        rw [eq_div_iff h4α] at h2
        refine ⟨mul_left_cancel₀ h4α ?_, mul_left_cancel₀ h4α ?_⟩
        · linear_combination (β * (2 * α) + (C ^ 2 - B ^ 2 - α ^ 2)) * h1 + h2
        · linear_combination (β * (2 * α) + (C ^ 2 - B ^ 2 - α ^ 2)) * h1 + h2 +
            (4 * α ^ 2) * h1
  · intro α β γ δ u hu
    have hi := mul_inv_cancel₀ hu
    refine ⟨?_, ?_, ?_⟩
    · unfold diagGauge diagSl2
      rw [inv_inv, Matrix.mul_fin_two, Matrix.mul_fin_two]
      refine e22 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
      · linear_combination α * hi
      · ring
      · ring
      · linear_combination (-α) * hi
    · unfold diagGauge sl2Matrix
      rw [inv_inv, Matrix.mul_fin_two, Matrix.mul_fin_two]
      refine e22 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
      · linear_combination β * hi
      · ring
      · ring
      · linear_combination (-β) * hi
    · linear_combination (δ * γ * (u * u⁻¹ + 1)) * hi
  · intro lam _
    unfold antipodal
    simp only [map_neg, map_inv₀, Complex.conj_conj, inv_neg, inv_inv, neg_neg]
  · intro f
    constructor
    · intro h
      obtain ⟨_, hb, hc'⟩ := coef (f.cNeg1 + starRingEnd ℂ f.c1) (f.c0 - starRingEnd ℂ f.c0)
        (f.c1 + starRingEnd ℂ f.cNeg1) (fun lam hl => by
          have e := h lam hl
          rw [hev] at e
          unfold SimpleLaurent.eval at e
          linear_combination e)
      exact ⟨by linear_combination hc', by linear_combination (-1 : ℂ) * hb⟩
    · rintro ⟨h1, h2⟩ lam _
      have h1' : starRingEnd ℂ f.c1 = -f.cNeg1 := by
        rw [h1, map_neg, Complex.conj_conj]
      rw [hev]
      unfold SimpleLaurent.eval
      linear_combination lam⁻¹ * h1' - h2 + lam * h1
  · intro A hX hY _
    have hent : ∀ (lam : ℂ) (i j : Fin 2),
        A.eval lam i j = lam⁻¹ * A.X i j + A.Y i j + lam * A.Z i j := fun _ _ _ => rfl
    have hc : ∀ (lam : ℂ) (i j : Fin 2), starRingEnd ℂ (A.eval (antipodal lam) i j) =
        starRingEnd ℂ (A.X i j) * (-lam) + starRingEnd ℂ (A.Y i j) +
          starRingEnd ℂ (A.Z i j) * (-lam⁻¹) := by
      intro lam i j
      rw [hent, map_add, map_add, map_mul, map_mul, ha2, ha1]
      ring
    have hX' : starRingEnd ℂ (A.X 0 0) + starRingEnd ℂ (A.X 1 1) = 0 := by
      rw [← map_add, hX, map_zero]
    have hY' : starRingEnd ℂ (A.Y 0 0) + starRingEnd ℂ (A.Y 1 1) = 0 := by
      rw [← map_add, hY, map_zero]
    constructor
    · intro h
      have c00 := coef (A.X 0 0 + starRingEnd ℂ (A.Z 1 1)) (A.Y 0 0 - starRingEnd ℂ (A.Y 1 1))
        (A.Z 0 0 + starRingEnd ℂ (A.X 1 1)) (fun lam hl => by
          have h' := h lam hl
          rw [hJ] at h'
          have e : starRingEnd ℂ (A.eval (antipodal lam) 1 1) = A.eval lam 0 0 :=
            congrFun (congrFun h' 0) 0
          rw [hc, hent] at e
          linear_combination (-1 : ℂ) * e)
      have c01 := coef (A.X 0 1 - starRingEnd ℂ (A.Z 1 0)) (A.Y 0 1 + starRingEnd ℂ (A.Y 1 0))
        (A.Z 0 1 - starRingEnd ℂ (A.X 1 0)) (fun lam hl => by
          have h' := h lam hl
          rw [hJ] at h'
          have e : -starRingEnd ℂ (A.eval (antipodal lam) 1 0) = A.eval lam 0 1 :=
            congrFun (congrFun h' 0) 1
          rw [hc, hent] at e
          linear_combination (-1 : ℂ) * e)
      have c10 := coef (A.X 1 0 - starRingEnd ℂ (A.Z 0 1)) (A.Y 1 0 + starRingEnd ℂ (A.Y 0 1))
        (A.Z 1 0 - starRingEnd ℂ (A.X 0 1)) (fun lam hl => by
          have h' := h lam hl
          rw [hJ] at h'
          have e : -starRingEnd ℂ (A.eval (antipodal lam) 0 1) = A.eval lam 1 0 :=
            congrFun (congrFun h' 1) 0
          rw [hc, hent] at e
          linear_combination (-1 : ℂ) * e)
      have c11 := coef (A.X 1 1 + starRingEnd ℂ (A.Z 0 0)) (A.Y 1 1 - starRingEnd ℂ (A.Y 0 0))
        (A.Z 1 1 + starRingEnd ℂ (A.X 0 0)) (fun lam hl => by
          have h' := h lam hl
          rw [hJ] at h'
          have e : starRingEnd ℂ (A.eval (antipodal lam) 0 0) = A.eval lam 1 1 :=
            congrFun (congrFun h' 1) 1
          rw [hc, hent] at e
          linear_combination (-1 : ℂ) * e)
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j
        · show A.Z 0 0 = starRingEnd ℂ (A.X 0 0)
          linear_combination c00.2.2 - hX'
        · show A.Z 0 1 = starRingEnd ℂ (A.X 1 0)
          linear_combination c01.2.2
        · show A.Z 1 0 = starRingEnd ℂ (A.X 0 1)
          linear_combination c10.2.2
        · show A.Z 1 1 = starRingEnd ℂ (A.X 1 1)
          linear_combination c11.2.2 - hX'
      · ext i j
        fin_cases i <;> fin_cases j
        · show A.Y 0 0 = -starRingEnd ℂ (A.Y 0 0)
          linear_combination c00.2.1 + hY'
        · show A.Y 0 1 = -starRingEnd ℂ (A.Y 1 0)
          linear_combination c01.2.1
        · show A.Y 1 0 = -starRingEnd ℂ (A.Y 0 1)
          linear_combination c10.2.1
        · show A.Y 1 1 = -starRingEnd ℂ (A.Y 1 1)
          linear_combination c11.2.1 + hY'
    · rintro ⟨hZ, hYs⟩ lam _
      have hz : ∀ i j : Fin 2, A.Z i j = starRingEnd ℂ (A.X j i) :=
        fun i j => congrFun (congrFun hZ i) j
      have hy : ∀ i j : Fin 2, A.Y i j = -starRingEnd ℂ (A.Y j i) :=
        fun i j => congrFun (congrFun hYs i) j
      have hz' : ∀ i j : Fin 2, starRingEnd ℂ (A.Z i j) = A.X j i := by
        intro i j
        rw [hz, Complex.conj_conj]
      rw [hJ]
      refine (e22 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_).trans (Matrix.eta_fin_two (A.eval lam)).symm
      · rw [hc, hent]
        linear_combination (-lam⁻¹) * hz' 1 1 - lam⁻¹ * hX - lam * hz 0 0 - lam * hX' + hY' -
          hy 0 0
      · rw [hc, hent]
        linear_combination lam⁻¹ * hz' 1 0 - lam * hz 0 1 - hy 0 1
      · rw [hc, hent]
        linear_combination lam⁻¹ * hz' 0 1 - lam * hz 1 0 - hy 1 0
      · rw [hc, hent]
        linear_combination (-lam⁻¹) * hz' 0 0 - lam⁻¹ * hX - lam * hz 1 1 - lam * hX' + hY' -
          hy 1 1
  · intro α β γ δ B C hα h
    have k1 : β.cNeg1 ^ 2 + δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 := by
      have a1 := (h 1 one_ne_zero).1
      have a2 := (h (-1) (neg_ne_zero.mpr one_ne_zero)).1
      have a3 := (h 2 two_ne_zero).1
      have a4 := (h (-2) (neg_ne_zero.mpr two_ne_zero)).1
      have a5 := (h 3 three_ne_zero).1
      unfold SimpleLaurent.eval at a1 a2 a3 a4 a5
      linear_combination a1 + (1 / 2) * a2 - 2 * a3 - (2 / 5) * a4 + (9 / 10) * a5
    have k2 : (α.cNeg1 + β.cNeg1) ^ 2 + δ.cNeg1 * γ.cNeg1 = C.cNeg1 ^ 2 := by
      have a1 := (h 1 one_ne_zero).2
      have a2 := (h (-1) (neg_ne_zero.mpr one_ne_zero)).2
      have a3 := (h 2 two_ne_zero).2
      have a4 := (h (-2) (neg_ne_zero.mpr two_ne_zero)).2
      have a5 := (h 3 three_ne_zero).2
      unfold SimpleLaurent.eval at a1 a2 a3 a4 a5
      linear_combination a1 + (1 / 2) * a2 - 2 * a3 - (2 / 5) * a4 + (9 / 10) * a5
    have hβ : 2 * α.cNeg1 * β.cNeg1 = C.cNeg1 ^ 2 - B.cNeg1 ^ 2 - α.cNeg1 ^ 2 := by
      linear_combination k2 - k1
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff (mul_ne_zero two_ne_zero hα)]
      linear_combination hβ
    · linear_combination k1
