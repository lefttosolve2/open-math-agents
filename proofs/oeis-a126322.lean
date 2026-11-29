import OMAStatements.S_oeis_a126322
import Mathlib

/-!
# Proof of OEIS A126322 Recurrence

We prove the 4-term cubic-in-n recurrence for A126322 by establishing an exact 3rd-order linear
ordinary differential equation for the generating series F = (-1 + 3 * X - 9 * X ^ 2) * S in
PowerSeries ℚ, derived from S ^ 2 = R, and extracting the coefficient of X ^ (n + 4) for n ≥ 4.
-/

namespace OMA.P_oeis_a126322

open OMA.S_oeis_a126322 PowerSeries

private noncomputable abbrev D := derivative ℚ

private lemma S_sq : S ^ 2 = R := by
  have hb : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  rw [S, ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' (by simp [R])), ← map_pow, hb,
    map_add, map_one, substAlgHom_X]
  ring

private lemma dR : D R = -6 + 18 * X - 144 * X ^ 3 := by
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
    (map_ofNat C c).symm
  rw [R]
  simp [D, e, Derivation.leibniz]
  simp only [map_ofNat]
  ring

private lemma two_R_mul_DS :
    2 * R * D S = (-6 + 18 * X - 144 * X ^ 3) * S := by
  have h1 := congrArg D S_sq
  rw [dR] at h1
  simp [D, sq, Derivation.leibniz] at h1
  have h2 : 2 * S * D S = -6 + 18 * X - 144 * X ^ 3 := by
    linear_combination h1
  calc
    2 * R * D S = 2 * S ^ 2 * D S := by rw [S_sq]
    _ = (2 * S * D S) * S := by ring
    _ = (-6 + 18 * X - 144 * X ^ 3) * S := by rw [h2]

private noncomputable def F : PowerSeries ℚ := (-1 + 3 * X - 9 * X ^ 2) * S

private lemma coeff_a (k : ℕ) : a k = (18 : ℚ)⁻¹ * coeff (k + 4) F := by
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
    (map_ofNat C c).symm
  have h18 : (18 : PowerSeries ℚ) * (18 : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [e])
  have hinv : (18 : PowerSeries ℚ)⁻¹ = C (18⁻¹ : ℚ) := by
    calc
      (18 : PowerSeries ℚ)⁻¹ = (C (18⁻¹ : ℚ) * C (18 : ℚ)) * (18 : PowerSeries ℚ)⁻¹ := by
        rw [← map_mul]; norm_num
      _ = C (18⁻¹ : ℚ) * ((18 : PowerSeries ℚ) * (18 : PowerSeries ℚ)⁻¹) := by
        rw [← e 18]; ring
      _ = C (18⁻¹ : ℚ) := by rw [h18, mul_one]
  rw [a, hinv, mul_comm, coeff_C_mul]
  congr 1
  simp only [F, map_add, map_sub, e, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow]
  have h2 : k + 4 ≠ 1 := by omega
  have h3 : k + 4 ≠ 2 := by omega
  have h4 : k + 4 ≠ 3 := by omega
  simp [h2, h3, h4]

private noncomputable def N1 : PowerSeries ℚ :=
  12 - 108 * X + 378 * X ^ 2 - 342 * X ^ 3 - 648 * X ^ 4 + 2592 * X ^ 5

private noncomputable def N2 : PowerSeries ℚ :=
  -144 + 1944 * X - 8856 * X ^ 2 + 13608 * X ^ 3 + 33048 * X ^ 4 - 174960 * X ^ 5
    + 211248 * X ^ 6 + 93312 * X ^ 7 - 559872 * X ^ 8

private noncomputable def N3 : PowerSeries ℚ :=
  1296 - 15984 * X + 64800 * X ^ 2 + 116640 * X ^ 3 - 2041200 * X ^ 4 + 7927632 * X ^ 5
    - 13460256 * X ^ 6 + 1049760 * X ^ 7 + 37791360 * X ^ 8 - 50388480 * X ^ 9
    - 6718464 * X ^ 10 + 80621568 * X ^ 11

private lemma hF1 : 2 * R * D F = N1 * S := by
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
    (map_ofNat C c).symm
  have hd : D F = (3 - 18 * X) * S + (-1 + 3 * X - 9 * X ^ 2) * D S := by
    rw [F]
    simp [D, e, Derivation.leibniz]
    simp only [map_ofNat]
    ring
  have hS1 := two_R_mul_DS
  calc
    2 * R * D F = 2 * R * ((3 - 18 * X) * S) + (-1 + 3 * X - 9 * X ^ 2) * (2 * R * D S) := by
      rw [hd]; ring
    _ = 2 * R * ((3 - 18 * X) * S)
        + (-1 + 3 * X - 9 * X ^ 2) * ((-6 + 18 * X - 144 * X ^ 3) * S) := by rw [hS1]
    _ = N1 * S := by simp only [R, N1]; ring

private lemma hF2 : 4 * R ^ 2 * D (D F) = N2 * S := by
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
    (map_ofNat C c).symm
  have hd := congrArg D hF1
  have hN1 : D N1 = -108 + 756 * X - 1026 * X ^ 2 - 2592 * X ^ 3 + 12960 * X ^ 4 := by
    rw [N1]
    simp [D, e, Derivation.leibniz]
    simp only [map_ofNat]
    ring
  simp [D, e, Derivation.leibniz] at hd
  simp only [map_ofNat] at hd
  have hstep : 2 * D R * D F + 2 * R * D (D F) = D N1 * S + N1 * D S := by
    linear_combination hd
  have h1 := hF1
  have hS1 := two_R_mul_DS
  calc
    4 * R ^ 2 * D (D F) = 2 * R * (2 * R * D (D F)) := by ring
    _ = 2 * R * (D N1 * S + N1 * D S - 2 * D R * D F) := by
      rw [show 2 * R * D (D F) = D N1 * S + N1 * D S - 2 * D R * D F by linear_combination hstep]
    _ = 2 * R * D N1 * S + N1 * (2 * R * D S) - 2 * D R * (2 * R * D F) := by ring
    _ = 2 * R * D N1 * S + N1 * ((-6 + 18 * X - 144 * X ^ 3) * S) - 2 * D R * (N1 * S) := by
      rw [hS1, h1]
    _ = N2 * S := by rw [dR, hN1]; simp only [R, N1, N2]; ring

private lemma hF3 : 8 * R ^ 3 * D (D (D F)) = N3 * S := by
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
    (map_ofNat C c).symm
  have hd := congrArg D hF2
  have hN2 : D N2 = 1944 - 17712 * X + 40824 * X ^ 2 + 132192 * X ^ 3 - 874800 * X ^ 4
      + 1267488 * X ^ 5 + 653184 * X ^ 6 - 4478976 * X ^ 7 := by
    rw [N2]
    simp [D, e, Derivation.leibniz]
    simp only [map_ofNat]
    ring
  simp [D, sq, e, Derivation.leibniz] at hd
  simp only [map_ofNat] at hd
  have hstep : 8 * R * D R * D (D F) + 4 * R ^ 2 * D (D (D F)) = D N2 * S + N2 * D S := by
    linear_combination hd
  have h2 := hF2
  have hS1 := two_R_mul_DS
  calc
    8 * R ^ 3 * D (D (D F)) = 2 * R * (4 * R ^ 2 * D (D (D F))) := by ring
    _ = 2 * R * (D N2 * S + N2 * D S - 8 * R * D R * D (D F)) := by
      rw [show 4 * R ^ 2 * D (D (D F)) = D N2 * S + N2 * D S - 8 * R * D R * D (D F) by
        linear_combination hstep]
    _ = 2 * R * D N2 * S + N2 * (2 * R * D S) - 4 * D R * (4 * R ^ 2 * D (D F)) := by ring
    _ = 2 * R * D N2 * S + N2 * ((-6 + 18 * X - 144 * X ^ 3) * S) - 4 * D R * (N2 * S) := by
      rw [hS1, h2]
    _ = N3 * S := by rw [dR, hN2]; simp only [R, N2, N3]; ring

private lemma ode_F :
    (25 * X ^ 3 - 150 * X ^ 4 + 225 * X ^ 5 - 900 * X ^ 7) * D (D (D F))
      + (105 * X ^ 2 - 855 * X ^ 3 + 1620 * X ^ 4 - 9180 * X ^ 6) * D (D F)
      + (672 * X - 3582 * X ^ 2 + 3078 * X ^ 3 - 17172 * X ^ 5) * D F
      + (4032 * X - 25272 * X ^ 2 + 29484 * X ^ 3 + 200448 * X ^ 4) * F = 0 := by
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
    (map_ofNat C c).symm
  have hmul :
      8 * R ^ 3 *
        ((25 * X ^ 3 - 150 * X ^ 4 + 225 * X ^ 5 - 900 * X ^ 7) * D (D (D F))
          + (105 * X ^ 2 - 855 * X ^ 3 + 1620 * X ^ 4 - 9180 * X ^ 6) * D (D F)
          + (672 * X - 3582 * X ^ 2 + 3078 * X ^ 3 - 17172 * X ^ 5) * D F
          + (4032 * X - 25272 * X ^ 2 + 29484 * X ^ 3 + 200448 * X ^ 4) * F) = 0 := by
    calc
      8 * R ^ 3 *
          ((25 * X ^ 3 - 150 * X ^ 4 + 225 * X ^ 5 - 900 * X ^ 7) * D (D (D F))
            + (105 * X ^ 2 - 855 * X ^ 3 + 1620 * X ^ 4 - 9180 * X ^ 6) * D (D F)
            + (672 * X - 3582 * X ^ 2 + 3078 * X ^ 3 - 17172 * X ^ 5) * D F
            + (4032 * X - 25272 * X ^ 2 + 29484 * X ^ 3 + 200448 * X ^ 4) * F)
          = (25 * X ^ 3 - 150 * X ^ 4 + 225 * X ^ 5 - 900 * X ^ 7) * (8 * R ^ 3 * D (D (D F)))
            + 2 * R * (105 * X ^ 2 - 855 * X ^ 3 + 1620 * X ^ 4 - 9180 * X ^ 6)
                * (4 * R ^ 2 * D (D F))
            + 4 * R ^ 2 * (672 * X - 3582 * X ^ 2 + 3078 * X ^ 3 - 17172 * X ^ 5)
                * (2 * R * D F)
            + 8 * R ^ 3 * (4032 * X - 25272 * X ^ 2 + 29484 * X ^ 3 + 200448 * X ^ 4) * F := by
          ring
      _ = (25 * X ^ 3 - 150 * X ^ 4 + 225 * X ^ 5 - 900 * X ^ 7) * (N3 * S)
            + 2 * R * (105 * X ^ 2 - 855 * X ^ 3 + 1620 * X ^ 4 - 9180 * X ^ 6) * (N2 * S)
            + 4 * R ^ 2 * (672 * X - 3582 * X ^ 2 + 3078 * X ^ 3 - 17172 * X ^ 5) * (N1 * S)
            + 8 * R ^ 3 * (4032 * X - 25272 * X ^ 2 + 29484 * X ^ 3 + 200448 * X ^ 4)
                * ((-1 + 3 * X - 9 * X ^ 2) * S) := by
          rw [hF3, hF2, hF1, F]
      _ = 0 := by simp only [R, N1, N2, N3]; ring
  have hRne : (8 * R ^ 3 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have hc := congrArg constantCoeff h0
    simp [R, e] at hc
  exact (mul_eq_zero.mp hmul).resolve_left hRne

end OMA.P_oeis_a126322

open OMA.S_oeis_a126322 OMA.P_oeis_a126322 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a126322.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
    (map_ofNat C c).symm
  have hX (k : ℕ) (G : ℚ⟦X⟧) : coeff (k + 1) (X * G) = coeff k G := by
    rw [← pow_one X, coeff_X_pow_mul']
    simp
  have h := congrArg (coeff (m + 8)) ode_F
  have h0 : (coeff (m + 8)) (0 : PowerSeries ℚ) = 0 := map_zero _
  rw [h0] at h
  simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, e, coeff_C_mul,
    coeff_X_pow_mul', hX, D, coeff_derivative] at h
  have hsub :
      m + 4 - 1 = m + 3 ∧ m + 4 - 2 = m + 2 ∧ m + 4 - 3 = m + 1 ∧ m + 4 - 4 = m := by omega
  rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2,
    coeff_a (m + 4), coeff_a (m + 3), coeff_a (m + 2), coeff_a (m + 1), coeff_a m]
  have hm :
      m + 8 - 7 = m + 1 ∧ m + 8 - 6 = m + 2 ∧ m + 8 - 5 = m + 3 ∧ m + 8 - 4 = m + 4
        ∧ m + 8 - 3 = m + 5 ∧ m + 8 - 2 = m + 6 ∧ m + 8 - 1 = m + 7 := by omega
  simp only [show 7 ≤ m + 8 by omega, show 6 ≤ m + 8 by omega, show 5 ≤ m + 8 by omega,
    show 4 ≤ m + 8 by omega, show 3 ≤ m + 8 by omega, show 2 ≤ m + 8 by omega,
    ↓reduceIte, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
    hm.2.2.2.2.1, hm.2.2.2.2.2.1] at h
  have hidx :
      m + 1 + 1 + 1 + 1 = m + 4 ∧ m + 2 + 1 + 1 = m + 4 ∧ m + 3 + 1 = m + 4
        ∧ m + 3 + 1 + 1 + 1 = m + 6 ∧ m + 4 + 1 + 1 = m + 6 ∧ m + 5 + 1 = m + 6
        ∧ m + 4 + 1 + 1 + 1 = m + 7 ∧ m + 5 + 1 + 1 = m + 7 ∧ m + 6 + 1 = m + 7
        ∧ m + 5 + 1 + 1 + 1 = m + 8 ∧ m + 6 + 1 + 1 = m + 8 ∧ m + 7 + 1 = m + 8 := by omega
  have hidx2 :
      m + 4 + 4 = m + 8 ∧ m + 3 + 4 = m + 7 ∧ m + 2 + 4 = m + 6 ∧ m + 1 + 4 = m + 5 := by omega
  rw [hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2.1, hidx.2.2.2.2.1, hidx.2.2.2.2.2.1,
    hidx.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.2.1,
    hidx.2.2.2.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.2.2.2.2] at h
  rw [hidx2.1, hidx2.2.1, hidx2.2.2.1, hidx2.2.2.2]
  push_cast at h ⊢
  linear_combination h / 18
