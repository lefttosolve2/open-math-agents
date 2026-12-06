import OMAReductions.R_EulerBrick_cuboidThree_R1

/-!
Proof of `H1` for `EulerBrick.cuboidThree.R1`.
-/

open Polynomial in
theorem OMA.solution :
    OMA.R_EulerBrick_cuboidThree_R1.H1 := by
  intro h a b c hgcd ha hb hc hab hbc hca h1 h2
  have hirrQ := h hgcd ha hb hc hab hbc hca h1 h2
  unfold EulerBrick.CuboidThreeFor
  set p : ℤ[X] :=
    X ^ 12 + C (6 * c ^ 2 - 2 * a ^ 2 - 2 * b ^ 2) * X ^ 10
      + C (c ^ 4 + b ^ 4 + a ^ 4 + 4 * a ^ 2 * c ^ 2 + 4 * b ^ 2 * c ^ 2 - 12 * b ^ 2 * a ^ 2)
        * X ^ 8
      + C (6 * a ^ 4 * c ^ 2 + 6 * c ^ 2 * b ^ 4 - 8 * a ^ 2 * b ^ 2 * c ^ 2
        - 2 * c ^ 4 * a ^ 2 - 2 * c ^ 4 * b ^ 2 - 2 * a ^ 4 * b ^ 2 - 2 * b ^ 4 * a ^ 2) * X ^ 6
      + C (4 * c ^ 2 * b ^ 4 * a ^ 2 + 4 * a ^ 4 * c ^ 2 * b ^ 2
        - 12 * c ^ 4 * a ^ 2 * b ^ 2 + c ^ 4 * a ^ 4 + c ^ 4 * b ^ 4 + a ^ 4 * b ^ 4) * X ^ 4
      + C (6 * a ^ 4 * c ^ 2 * b ^ 4 - 2 * c ^ 4 * a ^ 4 * b ^ 2 - 2 * c ^ 4 * a ^ 2 * b ^ 4)
        * X ^ 2
      + C (c ^ 4 * a ^ 4 * b ^ 4)
  have hmonic : p.Monic := by
    have h1' : (X ^ 12 + (C (6 * c ^ 2 - 2 * a ^ 2 - 2 * b ^ 2) * X ^ 10
      + C (c ^ 4 + b ^ 4 + a ^ 4 + 4 * a ^ 2 * c ^ 2 + 4 * b ^ 2 * c ^ 2 - 12 * b ^ 2 * a ^ 2)
        * X ^ 8
      + C (6 * a ^ 4 * c ^ 2 + 6 * c ^ 2 * b ^ 4 - 8 * a ^ 2 * b ^ 2 * c ^ 2
        - 2 * c ^ 4 * a ^ 2 - 2 * c ^ 4 * b ^ 2 - 2 * a ^ 4 * b ^ 2 - 2 * b ^ 4 * a ^ 2) * X ^ 6
      + C (4 * c ^ 2 * b ^ 4 * a ^ 2 + 4 * a ^ 4 * c ^ 2 * b ^ 2
        - 12 * c ^ 4 * a ^ 2 * b ^ 2 + c ^ 4 * a ^ 4 + c ^ 4 * b ^ 4 + a ^ 4 * b ^ 4) * X ^ 4
      + C (6 * a ^ 4 * c ^ 2 * b ^ 4 - 2 * c ^ 4 * a ^ 4 * b ^ 2 - 2 * c ^ 4 * a ^ 2 * b ^ 4)
        * X ^ 2
      + C (c ^ 4 * a ^ 4 * b ^ 4))).Monic := by
      apply (monic_X_pow 12).add_of_left
      compute_degree!
    convert h1' using 1
    ring
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mpr hirrQ
