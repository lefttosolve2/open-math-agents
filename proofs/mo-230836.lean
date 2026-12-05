import OMAStatements.S_mo_230836

/-!
# Proof of OMA.S_mo_230836.main

For any commutative ring `R` with derivation `D : Derivation ℤ R R`, entrywise differentiation
`A ↦ A.map D` satisfies `1.map D = 0` and `(A * B).map D = A.map D * B + A * B.map D`.
Hence `act D 1 x = x` and `act D (g * h) x = act D g (act D h x)` follow by matrix
multiplication associativity and `h * h⁻¹ = 1`.
-/

namespace OMA.P_mo_230836

open scoped BigOperators

private lemma map_deriv_one {R : Type} [CommRing R] (D : Derivation ℤ R R) (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private lemma map_deriv_mul {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    D.leibniz, smul_eq_mul]
  rw [Finset.sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring)
    (Finset.sum_congr rfl fun k _ => by ring)

end OMA.P_mo_230836

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  constructor
  · simp [OMA.S_mo_230836.act, OMA.P_mo_230836.map_deriv_one]
  · intro g h
    let G : Matrix (Fin n) (Fin n) R := g
    let G' : Matrix (Fin n) (Fin n) R := (g⁻¹ : GL (Fin n) R)
    let H : Matrix (Fin n) (Fin n) R := h
    let H' : Matrix (Fin n) (Fin n) R := (h⁻¹ : GL (Fin n) R)
    have hHH' : H * H' = 1 := by
      simp [H, H']
    have hGH : ((g * h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = G * H := rfl
    have hGH' : (((g * h)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = H' * G' := by
      rw [mul_inv_rev]
      rfl
    dsimp only [OMA.S_mo_230836.act]
    rw [hGH, hGH', OMA.P_mo_230836.map_deriv_mul]
    calc
      G * H * x * (H' * G') + (G.map D * H + G * H.map D) * (H' * G')
          = G * (H * x * H') * G' + G.map D * (H * H') * G' + G * (H.map D * H') * G' := by
            simp only [add_mul, mul_assoc, add_assoc]
      _ = G * (H * x * H') * G' + G.map D * 1 * G' + G * (H.map D * H') * G' := by
            rw [hHH']
      _ = G * (H * x * H' + H.map D * H') * G' + G.map D * G' := by
            simp only [Matrix.mul_one, mul_add, add_mul]
            abel
