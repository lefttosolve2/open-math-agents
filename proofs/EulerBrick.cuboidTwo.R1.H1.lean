import OMAReductions.R_EulerBrick_cuboidTwo_R1

/-!
Proof of `H1` for `EulerBrick.cuboidTwo.R1`.
-/

open Polynomial in
theorem OMA.solution :
    OMA.R_EulerBrick_cuboidTwo_R1.H1 := by
  intro h a b hcop ha hb hab
  have hirrQ := h hcop ha hb hab
  unfold EulerBrick.CuboidTwoFor
  set p : ℤ[X] :=
    X ^ 10 + C ((2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 2) * (3 * (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2)) * X ^ 8
      + C (((b : ℤ) ^ 8 + 10 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6 + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4
        - 14 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 6
      - C ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((b : ℤ) ^ 8 - 14 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6
        + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 + 10 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 4
      - C ((a : ℤ) ^ 6 * (b : ℤ) ^ 6 * ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2)
        * (-2 * (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 2)) * X ^ 2
      - C ((b : ℤ) ^ 10 * (a : ℤ) ^ 10)
  have hmonic : p.Monic := by
    have h1 : (X ^ 10 + (C ((2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 2) * (3 * (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2)) * X ^ 8
      + C (((b : ℤ) ^ 8 + 10 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6 + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4
        - 14 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 6
      - C ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((b : ℤ) ^ 8 - 14 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6
        + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 + 10 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 4
      - C ((a : ℤ) ^ 6 * (b : ℤ) ^ 6 * ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2)
        * (-2 * (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 2)) * X ^ 2
      - C ((b : ℤ) ^ 10 * (a : ℤ) ^ 10))).Monic := by
      apply monic_X_pow_add_of_degree_lt
      compute_degree!
    convert h1 using 1
    ring
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mpr hirrQ
