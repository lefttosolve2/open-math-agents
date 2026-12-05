import OMAStatements.S_mo_234749

namespace OMA.P_mo_234749
open OMA.S_mo_234749

theorem solution : ∀ (A B C D : Matrix (Fin 2) (Fin 2) ℝ),
    A * B = B * A → C * D = D * C →
    ((∀ t : ℝ, ((1-t) • A + t • C) * ((1-t) • B + t • D) =
      ((1-t) • B + t • D) * ((1-t) • A + t • C)) ↔
     A * D + C * B = B * C + D * A) := by
  intro A B C D hAB hCD
  have hexp : ∀ t : ℝ,
      ((1 - t) • A + t • C) * ((1 - t) • B + t • D) -
      ((1 - t) • B + t • D) * ((1 - t) • A + t • C) =
      ((1 - t) * t) • (A * D + C * B - (B * C + D * A)) := by
    intro t
    have h1 : ((1 - t) • A + t • C) * ((1 - t) • B + t • D) =
        ((1 - t) * (1 - t)) • (A * B) + ((1 - t) * t) • (A * D) +
        (t * (1 - t)) • (C * B) + (t * t) • (C * D) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h2 : ((1 - t) • B + t • D) * ((1 - t) • A + t • C) =
        ((1 - t) * (1 - t)) • (B * A) + ((1 - t) * t) • (B * C) +
        (t * (1 - t)) • (D * A) + (t * t) • (D * C) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1, h2, hAB, hCD]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have hhalf := hexp (1 / 2)
    rw [h (1 / 2), sub_self] at hhalf
    have hne : (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hz : A * D + C * B - (B * C + D * A) = 0 := (smul_eq_zero.mp hhalf.symm).resolve_left hne
    exact sub_eq_zero.mp hz
  · intro h t
    have ht := hexp t
    rw [h, sub_self, smul_zero] at ht
    exact sub_eq_zero.mp ht

end OMA.P_mo_234749

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := OMA.P_mo_234749.solution
