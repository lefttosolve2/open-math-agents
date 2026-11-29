import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1.H3
-- Credit: @dogaozden
-- G := bind₁ σ F with σ the two linear forms of the shear. Linear substitution cannot raise total
-- degree; G evaluates as F after the shear, and the shear is onto, so G = 0 would force F = 0.

open EuclideanGeometry MvPolynomial

theorem cC58078_lin (a b : ℝ) : (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]

theorem cC58078_deg (σ : Fin 2 → MvPolynomial (Fin 2) ℝ) (hσ : ∀ i, (σ i).totalDegree ≤ 1)
    (F : MvPolynomial (Fin 2) ℝ) : (bind₁ σ F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i _
  refine (totalDegree_pow _ _).trans ?_
  calc m i * (σ i).totalDegree ≤ m i * 1 := Nat.mul_le_mul_left _ (hσ i)
    _ = m i := mul_one _

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1.H3 := by
  intro t s d F hF hd
  let σ : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    if i = 0 then C 1 * X 0 + C t * X 1 else C s * X 0 + C (s * t + 1) * X 1
  have hσ : ∀ i, (σ i).totalDegree ≤ 1 := by
    intro i
    by_cases hi : i = 0
    · simp only [σ, hi, if_true]; exact cC58078_lin _ _
    · simp only [σ, hi, if_false]; exact cC58078_lin _ _
  have hev : ∀ x : Fin 2 → ℝ, eval x (bind₁ σ F) =
      eval (fun i : Fin 2 => if i = 0 then x 0 + t * x 1 else s * (x 0 + t * x 1) + x 1) F := by
    intro x
    have h := eval₂Hom_bind₁ (RingHom.id ℝ) x σ F
    refine h.trans ?_
    congr 1
    funext i
    by_cases hi : i = 0
    · subst hi; simp [σ] <;> ring
    · simp only [σ, hi, if_false]; simp <;> ring
  refine ⟨bind₁ σ F, ?_, (cC58078_deg σ hσ F).trans hd, fun p => hev (fun i => p i)⟩
  intro hG
  apply hF
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  have hy := hev (fun i => if i = 0 then y 0 - t * (y 1 - s * y 0) else y 1 - s * y 0)
  rw [hG, map_zero] at hy
  rw [hy]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp <;> ring
