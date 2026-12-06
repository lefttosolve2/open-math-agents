import OMAStatements.S_mo_311838

open Polynomial

private lemma charpoly_antidiag {k : Type*} [Field k] (a b : k) :
    Matrix.charpoly !![(0 : k), a; b, 0] = X ^ 2 - C (a * b) := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_311838.main := by
  intro k _
  constructor
  · rintro ⟨a, b, _, _, hsep⟩
    rw [charpoly_antidiag] at hsep
    intro h2
    have hderiv : Polynomial.derivative (X ^ 2 - C (a * b)) = 0 := by
      have h2p : (2 : k[X]) = 0 := by
        rw [← map_ofNat C 2, h2, map_zero]
      simp [show (1 + 1 : k[X]) = 2 by norm_num, h2p]
    rw [Polynomial.Separable, hderiv] at hsep
    have hu : IsUnit (X ^ 2 - C (a * b)) := isCoprime_zero_right.mp hsep
    have hdeg : (X ^ 2 - C (a * b)).natDegree = 2 := by compute_degree!
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  · intro h2
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    rw [charpoly_antidiag, mul_one, map_one]
    rw [Polynomial.Separable]
    have hderiv : Polynomial.derivative (X ^ 2 - (1 : k[X])) = C (2 : k) * X := by
      simp [show (1 + 1 : k[X]) = C (2 : k) by rw [map_ofNat]; norm_num]
    rw [hderiv]
    refine ⟨-1, C ((2 : k)⁻¹) * X, ?_⟩
    have hinv : C (2 : k)⁻¹ * C (2 : k) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h2, map_one]
    calc (-1 : k[X]) * (X ^ 2 - 1) + C (2 : k)⁻¹ * X * (C (2 : k) * X)
        = -X ^ 2 + 1 + (C (2 : k)⁻¹ * C (2 : k)) * X ^ 2 := by ring
      _ = 1 := by rw [hinv]; ring
