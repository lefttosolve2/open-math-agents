import OMAStatements.S_mo_484620

/-!
# Disproof of OMA.S_mo_484620.main

Refutes the claim over `AlgebraicClosure (ZMod 3)` by choosing `i` with `i^2 = -1`,
`lam = -1 + i`, and the point `P = (-i, 1)` above `x = -(lam ^ 2)` (`n = 2`) on the
ordinary Legendre curve `y^2 = x(x - 1)(x - lam)`. One checks `2 • P = (-1, 1 - i) ≠ 0`,
`3 • P = (1, 0)`, and `6 • P = 0`, so `2 • P` witnesses `IsOrdinary 3 (legendre lam)`
while `3 ∣ addOrderOf P`, refuting `Nat.Coprime (addOrderOf P) 3`.
-/

namespace OMA.P_mo_484620

open OMA.S_mo_484620

theorem main :
    ¬ (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ lam : AlgebraicClosure (ZMod p), lam ≠ 0 → lam ≠ 1 →
          IsOrdinary p (legendre lam) →
            ∀ n : ℕ, ∀ P : (legendre lam).toAffine.Point,
              (P.xRep = ![lam ^ n, 1] ∨ P.xRep = ![-(lam ^ n), 1]) →
                Nat.Coprime (addOrderOf P) p) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := AlgebraicClosure (ZMod 3)
  have h3 : (3 : K) = 0 := by
    change ((3 : ℕ) : K) = 0
    rw [← map_natCast (algebraMap (ZMod 3) K) 3, ZMod.natCast_self 3, map_zero]
  have h2 : (2 : K) ≠ 0 := by
    intro h2z
    exact one_ne_zero (by linear_combination h3 - h2z : (1 : K) = 0)
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C (1 : K)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_add_C (by decide : 0 < 2) (1 : K)]
    decide
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C (1 : K)) hdeg
  have hi2 : i ^ 2 = -1 := by
    have hr : i ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using hi
    exact eq_neg_of_add_eq_zero_left hr
  have hi_ne0 : i ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hi2
    exact one_ne_zero (by linear_combination hi2 : (1 : K) = 0)
  have hi_ne1 : i ≠ 1 := by
    intro h1
    rw [h1, one_pow] at hi2
    exact one_ne_zero (by linear_combination h3 - hi2 : (1 : K) = 0)
  have hi_ne_neg1 : i ≠ -1 := by
    intro hm1
    rw [hm1, neg_one_sq] at hi2
    exact one_ne_zero (by linear_combination h3 - hi2 : (1 : K) = 0)
  let lam : K := -1 + i
  have hlam0 : lam ≠ 0 := by
    intro hz
    exact hi_ne1 (by linear_combination hz : i = 1)
  have hlam1 : lam ≠ 1 := by
    intro ho
    exact hi_ne_neg1 (by linear_combination ho + h3 : i = -1)
  have h1mi : (1 - i : K) ≠ 0 := sub_ne_zero.mpr hi_ne1.symm
  let W := (legendre lam).toAffine
  have hP_ns : W.Nonsingular (-i) 1 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inr (by simp [W, legendre, h2])⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W, legendre]
    linear_combination (2 * i + 1) * hi2 - i * h3
  have hP2_ns : W.Nonsingular (-1) (1 - i) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inr (by simp [W, legendre, h2, h1mi])⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W, legendre]
    linear_combination hi2
  have hP3_ns : W.Nonsingular 1 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inl ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp only [W, legendre]
      ring
    · simp only [W, legendre]
      intro hz
      exact hlam1 (by linear_combination hz : lam = 1)
  let P : W.Point := WeierstrassCurve.Affine.Point.some (-i) 1 hP_ns
  let P2 : W.Point := WeierstrassCurve.Affine.Point.some (-1) (1 - i) hP2_ns
  let P3 : W.Point := WeierstrassCurve.Affine.Point.some 1 0 hP3_ns
  have hnegY1 : (1 : K) ≠ W.negY (-i) 1 := by
    simp only [W, WeierstrassCurve.Affine.negY, legendre]
    intro hz
    exact h2 (by linear_combination hz : (2 : K) = 0)
  have hnegY2 : (1 - i : K) ≠ W.negY (-i) 1 := by
    simp only [W, WeierstrassCurve.Affine.negY, legendre]
    intro hz
    exact hi_ne_neg1 (by linear_combination -hz + h3 : i = -1)
  have hPP : P + P = P2 := by
    dsimp only [P, P2]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hnegY1, WeierstrassCurve.Affine.Point.some.injEq]
    have hslope : W.slope (-i) (-i) 1 1 = -i := by
      simp only [W, WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, legendre, ite_true]
      rw [if_neg (by intro hz; exact h2 (by linear_combination hz : (2 : K) = 0))]
      rw [div_eq_iff (by intro hz; exact h2 (by linear_combination hz))]
      linear_combination 5 * hi2 + (i - 2) * h3
    rw [hslope]
    simp only [W, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, legendre]
    constructor
    · linear_combination hi2 + i * h3
    · linear_combination (i + 4) * hi2 - 2 * h3
  have hP2P : P2 + P = P3 := by
    dsimp only [P2, P, P3]
    rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hnegY2, WeierstrassCurve.Affine.Point.some.injEq]
    have hslope : W.slope (-1) (-i) (1 - i) 1 = 1 - i := by
      simp only [W, WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY, legendre]
      rw [if_neg (by intro hz; exact hi_ne1 (by linear_combination hz))]
      rw [div_eq_iff (by intro hz; exact hi_ne1 (by linear_combination hz))]
      linear_combination hi2 - i * h3
    rw [hslope]
    simp only [W, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, legendre]
    constructor
    · linear_combination hi2
    · linear_combination -(1 - i) * hi2 - (1 - i) * h3
  have hP3P3 : P3 + P3 = 0 := by
    dsimp only [P3]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      (by simp [W, WeierstrassCurve.Affine.negY, legendre])
  have h2P : (2 : ℕ) • P = P2 := by
    rw [two_nsmul, hPP]
  have h3P : (3 : ℕ) • P = P3 := by
    change (2 + 1 : ℕ) • P = P3
    rw [add_nsmul, one_nsmul, h2P, hP2P]
  have h6P : (6 : ℕ) • P = 0 := by
    change (3 + 3 : ℕ) • P = 0
    rw [add_nsmul, h3P, hP3P3]
  have hP2_ne0 : P2 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hP2_ns
  have hord : IsOrdinary 3 (legendre lam) := by
    refine ⟨P2, hP2_ne0, ?_⟩
    change (1 + 1 + 1 : ℕ) • P2 = 0
    simp only [add_nsmul, one_nsmul]
    calc
      P2 + P2 + P2 = (P + P) + (P + P) + (P + P) := by rw [hPP]
      _ = ((P + P) + P) + ((P + P) + P) := by abel
      _ = 0 := by rw [hPP, hP2P, hP3P3]
  have hxP : P.xRep = ![lam ^ 2, 1] ∨ P.xRep = ![-(lam ^ 2), 1] := by
    right
    dsimp only [P]
    have hx_eq : (-i : K) = -(lam ^ 2) := by
      change (-i : K) = -((-1 + i) ^ 2)
      linear_combination hi2 - i * h3
    rw [WeierstrassCurve.Affine.Point.xRep_some, hx_eq]
  have hcop : Nat.Coprime (addOrderOf P) 3 :=
    h 3 (by decide) lam hlam0 hlam1 hord 2 P hxP
  have hdvd6 : addOrderOf P ∣ 6 := addOrderOf_dvd_of_nsmul_eq_zero h6P
  have hdvd2 : addOrderOf P ∣ 2 := hcop.dvd_of_dvd_mul_right (by simpa using hdvd6)
  have h2P_zero : (2 : ℕ) • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd2
  exact hP2_ne0 (h2P ▸ h2P_zero)

end OMA.P_mo_484620

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) :=
  OMA.P_mo_484620.main
