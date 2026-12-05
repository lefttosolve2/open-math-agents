import OMAStatements.S_mo_484620
import Mathlib

-- Counterexample: p = 3, lam a root of X^2 - X - 1 (so lam lies in F_9), n = 0 and the point
-- P = (-1, lam) above -lam^0 = -1. The curve is ordinary and P has order exactly 3.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) := by
  intro h
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure (ZMod 3)) (n := 2) (by norm_num)
  have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (AlgebraicClosure (ZMod 3)) 3
  obtain ⟨lam, hlam⟩ : ∃ lam : AlgebraicClosure (ZMod 3), lam ^ 2 = lam + 1 :=
    ⟨i - 1, by linear_combination hi - i * h3⟩
  have hl0 : lam ≠ 0 := by
    rintro rfl
    simp at hlam
  have hl1 : lam ≠ 1 := by
    rintro rfl
    exact one_ne_zero (by linear_combination (-1 : AlgebraicClosure (ZMod 3)) * hlam)
  have hnegY : (OMA.S_mo_484620.legendre lam).toAffine.negY (-1) lam = -lam := by
    simp [WeierstrassCurve.Affine.negY, OMA.S_mo_484620.legendre]
  have hne : lam ≠ -lam := by
    intro heq
    exact hl0 (by linear_combination (-1 : AlgebraicClosure (ZMod 3)) * heq + lam * h3)
  have hy : lam ≠ (OMA.S_mo_484620.legendre lam).toAffine.negY (-1) lam := by
    rw [hnegY]
    exact hne
  have hns : (OMA.S_mo_484620.legendre lam).toAffine.Nonsingular (-1) lam := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp only [OMA.S_mo_484620.legendre]
    refine ⟨by linear_combination hlam + (1 + lam) * h3, Or.inr ?_⟩
    intro heq
    exact hl0 (by linear_combination (-1 : AlgebraicClosure (ZMod 3)) * heq + lam * h3)
  obtain ⟨l, hldef, hl⟩ : ∃ l : AlgebraicClosure (ZMod 3),
      (OMA.S_mo_484620.legendre lam).toAffine.slope (-1) (-1) lam lam = l ∧ l * lam = 1 := by
    refine ⟨_, rfl, ?_⟩
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, hnegY, div_mul_eq_mul_div,
      div_eq_iff (sub_ne_zero.mpr hne)]
    simp only [OMA.S_mo_484620.legendre]
    linear_combination (lam + lam ^ 2) * h3
  have hX : (OMA.S_mo_484620.legendre lam).toAffine.addX (-1) (-1) l = -1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hl0)
    simp only [WeierstrassCurve.Affine.addX, OMA.S_mo_484620.legendre]
    linear_combination (l * lam + 1) * hl + (lam + 5) * hlam + (2 * lam + 2) * h3
  have h2 : WeierstrassCurve.Affine.Point.some (-1) lam hns + WeierstrassCurve.Affine.Point.some (-1) lam hns
      = -WeierstrassCurve.Affine.Point.some (-1) lam hns := by
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hy, neg_inj,
      WeierstrassCurve.Affine.Point.some.injEq, hldef]
    refine ⟨hX, ?_⟩
    rw [WeierstrassCurve.Affine.negAddY, hX]
    ring
  have h3P : 3 • WeierstrassCurve.Affine.Point.some (-1) lam hns = 0 := by
    have e : 3 • WeierstrassCurve.Affine.Point.some (-1) lam hns
        = 2 • WeierstrassCurve.Affine.Point.some (-1) lam hns
          + 1 • WeierstrassCurve.Affine.Point.some (-1) lam hns := add_nsmul _ 2 1
    rw [e, two_nsmul, one_nsmul, h2, neg_add_cancel]
  have hP0 : WeierstrassCurve.Affine.Point.some (-1) lam hns ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero hns
  have hc := h 3 (by norm_num) lam hl0 hl1 ⟨_, hP0, h3P⟩ 0 (WeierstrassCurve.Affine.Point.some (-1) lam hns)
    (Or.inr (by rw [WeierstrassCurve.Affine.Point.xRep_some]; simp))
  have hdvd : addOrderOf (WeierstrassCurve.Affine.Point.some (-1) lam hns) ∣ 3 :=
    addOrderOf_dvd_of_nsmul_eq_zero h3P
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3'
  · exact hP0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  · rw [h3'] at hc
    exact absurd hc (by decide)
