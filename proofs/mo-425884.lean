import OMAStatements.S_mo_425884

namespace OMA.P_mo_425884

open OMA.S_mo_425884

/-! ### Part 1: Appell–Humbert cocycle defect and Riemann symmetry -/

private theorem cocycle_defect_identity :
    ∀ d ω11 ω12 ω21 ω22 : Rat, ∀ z m1 n1 n2 : Rat × Rat,
      thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
        thetaExp d ω11 ω12 ω21 ω22 z n1 -
        thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
        2 * d * dot2 n2 m1 =
      d * (ω12 - ω21) * (n1.1 * n2.2 - n1.2 * n2.1) := by
  intro d ω11 ω12 ω21 ω22 z m1 n1 n2
  unfold thetaExp latticeShift bilin2 dot2
  grind

private theorem cocycle_iff_symmetric :
    ∀ d ω11 ω12 ω21 ω22 : Rat, d ≠ 0 →
      ((∀ z m1 n1 n2 : Rat × Rat,
        thetaExp d ω11 ω12 ω21 ω22 (latticeShift ω11 ω12 ω21 ω22 z m1 n1) n2 +
          thetaExp d ω11 ω12 ω21 ω22 z n1 -
          thetaExp d ω11 ω12 ω21 ω22 z (n1.1 + n2.1, n1.2 + n2.2) +
          2 * d * dot2 n2 m1 = 0) ↔ ω12 = ω21) := by
  intro d ω11 ω12 ω21 ω22 hd
  constructor
  · intro hcoc
    have h0 := hcoc (0, 0) (0, 0) (1, 0) (0, 1)
    rw [cocycle_defect_identity] at h0
    grind
  · intro hsym z m1 n1 n2
    rw [cocycle_defect_identity, hsym]
    grind

/-! ### Part 2: Lefschetz algebrization dimensions -/

private theorem pow_ge_three (d : Nat) (hd : 3 ≤ d) : ∀ g : Nat, 1 ≤ g → 3 ≤ d ^ g
  | 0, hg => by omega
  | 1, _ => by rw [Nat.pow_one]; exact hd
  | k + 2, _ => by
    have ih : 3 ≤ d ^ (k + 1) := pow_ge_three d hd (k + 1) (by omega)
    have hmul : 3 * 3 ≤ d ^ (k + 1) * d := Nat.mul_le_mul ih hd
    rw [Nat.pow_succ]
    omega

private theorem lefschetz_algebrization :
    (∀ g : Nat, thetaDim 1 g = 1) ∧
    (∀ d g : Nat, 3 ≤ d → 1 ≤ g → 3 ≤ thetaDim d g) ∧
    thetaDim 3 1 - 1 = 2 ∧ thetaDim 3 2 - 1 = 8 :=
  ⟨fun g => Nat.one_pow g, fun d g hd hg => pow_ge_three d hd g hg, rfl, rfl⟩

/-! ### Part 3: Jacobi inversion via Riemann–Roch -/

private theorem jacobi_inversion_rr :
    ∀ ell sp g : Nat,
      (ell : Int) - (sp : Int) = (g : Int) + 1 - (g : Int) →
      1 ≤ ell ∧ (ell = 1 ↔ sp = 0) := by
  intro ell sp g hrr
  omega

/-! ### Part 4: Classical modular form `ϑ₃(τ)⁴` Fourier coefficients -/

private theorem modular_theta4_witnesses :
    theta4Coeff 0 = 1 ∧
    theta4Coeff 1 = 8 * sumDivNot4 1 ∧
    theta4Coeff 2 = 8 * sumDivNot4 2 ∧
    theta4Coeff 3 = 8 * sumDivNot4 3 ∧
    theta4Coeff 4 = 8 * sumDivNot4 4 ∧
    theta4Coeff 5 = 8 * sumDivNot4 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA.P_mo_425884

open OMA.S_mo_425884 OMA.P_mo_425884 in
theorem OMA.solution : type_of% @OMA.S_mo_425884.main :=
  ⟨⟨cocycle_defect_identity, cocycle_iff_symmetric⟩,
   lefschetz_algebrization,
   jacobi_inversion_rr,
   modular_theta4_witnesses⟩
