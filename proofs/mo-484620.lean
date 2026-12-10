import OMAStatements.S_mo_484620
import Mathlib

theorem OMA.S_mo_484620.ns_aux {K : Type*} [Field K] (h3 : (3 : K) = 0) (lam y : K)
    (hl : lam ^ 2 - lam - 1 = 0) (hy : y ^ 2 = 1 + lam) :
    (OMA.S_mo_484620.legendre lam).toAffine.Nonsingular (-1) y := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  have hy0 : y ≠ 0 := by
    rintro rfl
    have hl' : lam = -1 := by linear_combination -hy
    subst hl'
    have : (1 : K) = 0 := by linear_combination hl
    exact one_ne_zero this
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [OMA.S_mo_484620.legendre]
  refine ⟨by linear_combination hy + (1 + lam) * h3, Or.inr ?_⟩
  intro h
  have : 2 * y = 0 := by linear_combination h
  exact hy0 ((mul_eq_zero.mp this).resolve_left h2)

theorem OMA.S_mo_484620.three_aux {K : Type*} [Field K] [DecidableEq K] (h3 : (3 : K) = 0)
    (lam y : K) (hl : lam ^ 2 - lam - 1 = 0) (hy : y ^ 2 = 1 + lam) :
    let Q : (OMA.S_mo_484620.legendre lam).toAffine.Point :=
      .some (-1) y (OMA.S_mo_484620.ns_aux h3 lam y hl hy)
    Q ≠ 0 ∧ 3 • Q = 0 := by
  intro Q
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  have hy0 : y ≠ 0 := by
    rintro rfl
    have hl' : lam = -1 := by linear_combination -hy
    subst hl'
    have : (1 : K) = 0 := by linear_combination hl
    exact one_ne_zero this
  have hQ0 : Q ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have hneg : y ≠ (OMA.S_mo_484620.legendre lam).toAffine.negY (-1) y := by
    simp only [WeierstrassCurve.Affine.negY, OMA.S_mo_484620.legendre]
    intro h
    have : 2 * y = 0 := by linear_combination h
    exact hy0 ((mul_eq_zero.mp this).resolve_left h2)
  have hx : (Q + Q).xRep = Q.xRep := by
    simp only [Q]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hneg,
      WeierstrassCurve.Affine.Point.xRep_some, WeierstrassCurve.Affine.Point.xRep_some]
    congr 1
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hneg]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      OMA.S_mo_484620.legendre]
    have hy2 : y - (-y - 0 * -1 - 0) = 2 * y := by ring
    rw [hy2]
    have hl1 : (1 : K) + lam ≠ 0 := by
      intro h
      rw [← hy] at h
      exact hy0 (pow_eq_zero_iff (by norm_num) |>.mp h)
    field_simp
    linear_combination (-(4 : K) * y ^ 2 + 24 + 29 * lam - 2 * y ^ 2 * lam) * h3
      + (19 : K) * hl + (10 * lam + 28) * hy
  rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp hx with h | h
  · exact absurd (add_eq_left.mp h) hQ0
  · refine ⟨hQ0, ?_⟩
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, h, neg_add_cancel]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) := by
  intro hmain
  have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := by
    have : ((3 : ℕ) : AlgebraicClosure (ZMod 3)) = 0 := by
      rw [← map_natCast (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))), ZMod.natCast_self,
        map_zero]
    exact_mod_cast this
  have h2 : (2 : AlgebraicClosure (ZMod 3)) ≠ 0 := by
    intro h
    have : (1 : AlgebraicClosure (ZMod 3)) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (5 : AlgebraicClosure (ZMod 3))
  set lam : AlgebraicClosure (ZMod 3) := (1 + s) / 2 with hlam
  have hl : lam ^ 2 - lam - 1 = 0 := by
    rw [hlam]
    field_simp
    linear_combination -hs
  obtain ⟨y, hy'⟩ := IsAlgClosed.exists_eq_mul_self (1 + lam)
  have hy : y ^ 2 = 1 + lam := by rw [hy']; ring
  have hl0 : lam ≠ 0 := by
    intro h
    rw [h] at hl
    have : (1 : AlgebraicClosure (ZMod 3)) = 0 := by linear_combination -hl
    exact one_ne_zero this
  have hl1 : lam ≠ 1 := by
    intro h
    rw [h] at hl
    have : (1 : AlgebraicClosure (ZMod 3)) = 0 := by linear_combination -hl
    exact one_ne_zero this
  obtain ⟨hQ0, hQ3⟩ := OMA.S_mo_484620.three_aux h3 lam y hl hy
  have hc := hmain 3 (by norm_num) lam hl0 hl1 ⟨_, hQ0, hQ3⟩ 0
    (WeierstrassCurve.Affine.Point.some (-1) y (OMA.S_mo_484620.ns_aux h3 lam y hl hy))
    (Or.inr (by rw [WeierstrassCurve.Affine.Point.xRep_some]; simp))
  rw [addOrderOf_eq_prime hQ3 hQ0] at hc
  norm_num at hc
