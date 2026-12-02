import OMAStatements.S_mo_20814

namespace OMA.Sol20814

open Matrix

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

theorem det2 (X : SL2) :
    (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (X : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
  have := X.2
  rwa [Matrix.det_fin_two] at this

theorem cen (X : SL2) : X ∈ Subgroup.center SL2 ↔
    (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧ (X : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
      (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, -, hr⟩
    refine ⟨?_, ?_, ?_⟩ <;> rw [← hr, Matrix.scalar_apply]
    · exact Matrix.diagonal_apply_ne _ (by decide)
    · exact Matrix.diagonal_apply_ne _ (by decide)
    · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rintro ⟨h01, h10, hd⟩
    have hdet := det2 X
    refine ⟨(X : Matrix (Fin 2) (Fin 2) ℤ) 0 0, ?_, ?_⟩
    · simp only [Fintype.card_fin]
      rw [h01, h10] at hdet
      rw [← hd] at hdet
      nlinarith
    · ext i j
      rw [Matrix.scalar_apply]
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, h01, h10, hd]

theorem tr2 (X : SL2) (hX : X ∉ Subgroup.center SL2) (h2 : X ^ 2 ∈ Subgroup.center SL2) :
    (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
  rw [cen] at hX h2
  obtain ⟨h01, h10, hd⟩ := h2
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul, sq, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 hd
  by_contra ht
  apply hX
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_right_injective₀ ht); simp only [mul_zero]; nlinarith
  · apply (mul_right_injective₀ ht); simp only [mul_zero]; nlinarith
  · have : ((X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1) *
        ((X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 - (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 0 := by
      nlinarith
    have := (mul_eq_zero.mp this).resolve_left ht
    linarith

theorem tr3 (X : SL2) (hX : X ∉ Subgroup.center SL2) (h3 : X ^ 3 ∈ Subgroup.center SL2) :
    ((X : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ^ 2 = 1 := by
  have hdet := det2 X
  rw [cen] at hX h3
  obtain ⟨h01, h10, hd⟩ := h3
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul, pow_succ,
    pow_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 hd
  set a := (X : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set b := (X : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set c := (X : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set d := (X : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  by_contra ht
  have ht' : (a + d) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  apply hX
  have hz : b * c - a * d + 1 = 0 := by linarith
  have e1 : ((a + d) ^ 2 - 1) * b = 0 := by
    have : ((a + d) ^ 2 - 1) * b = (a * a + b * c) * b + (a * b + b * d) * d - b * (b * c - a * d + 1) := by ring
    rw [this, h01, hz]; ring
  have e2 : ((a + d) ^ 2 - 1) * c = 0 := by
    have : ((a + d) ^ 2 - 1) * c = (c * a + d * c) * a + (c * b + d * d) * c - c * (b * c - a * d + 1) := by ring
    rw [this, h10, hz]; ring
  have e3 : ((a + d) ^ 2 - 1) * (a - d) = 0 := by
    have : ((a + d) ^ 2 - 1) * (a - d) = ((a * a + b * c) * a + (a * b + b * d) * c) -
        ((c * a + d * c) * b + (c * b + d * d) * d) - (a - d) * (b * c - a * d + 1) := by ring
    rw [this, hd, hz]; ring
  refine ⟨(mul_eq_zero.mp e1).resolve_left ht', (mul_eq_zero.mp e2).resolve_left ht', ?_⟩
  have := (mul_eq_zero.mp e3).resolve_left ht'
  linarith

theorem final (a b c d p q r s : ℤ) (hA : a * d - b * c = 1) (hB : p * s - q * r = 1)
    (htA : a + d = 0) (htB : (p + s) ^ 2 = 1) (htAB : a * p + b * r + c * q + d * s = 0) :
    False := by
  have hd : d = -a := by linarith
  subst hd
  have key : 3 * b ^ 2 + (b * (p - s) - 2 * a * q) ^ 2 + 4 * q ^ 2 =
      b ^ 2 * ((p + s) ^ 2 - 1) - 4 * b ^ 2 * (p * s - q * r - 1) -
        4 * b * q * (a * p + b * r + c * q + -a * s) - 4 * q ^ 2 * ((a * -a - b * c) - 1) := by
    ring
  rw [htB, hB, htAB, hA] at key
  have hb : b = 0 := by nlinarith [sq_nonneg (b * (p - s) - 2 * a * q), sq_nonneg q, sq_nonneg b]
  subst hb
  nlinarith [sq_nonneg a]

end OMA.Sol20814

open OMA.Sol20814 in
theorem OMA.solution : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (s := Subgroup.center SL2) (f σ)
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (s := Subgroup.center SL2) (f τ)
  have hmem : ∀ (g : Equiv.Perm (Fin 3)) (X : SL2),
      (QuotientGroup.mk X : SL2 ⧸ Subgroup.center SL2) = f g →
      (X ∈ Subgroup.center SL2 ↔ g = 1) := by
    intro g X hX
    rw [← QuotientGroup.eq_one_iff, hX]
    exact ⟨fun h => hf (h.trans (map_one f).symm), fun h => by rw [h, map_one]⟩
  have hAc : A ∉ Subgroup.center SL2 := by rw [hmem σ A hA]; decide
  have hBc : B ∉ Subgroup.center SL2 := by rw [hmem τ B hB]; decide
  have hABc : A * B ∉ Subgroup.center SL2 := by
    rw [hmem (σ * τ) (A * B) (by rw [QuotientGroup.mk_mul, hA, hB, map_mul f σ τ])]; decide
  have hA2 : A ^ 2 ∈ Subgroup.center SL2 := by
    rw [hmem (σ ^ 2) (A ^ 2) (by rw [QuotientGroup.mk_pow, hA, map_pow])]; decide
  have hB3 : B ^ 3 ∈ Subgroup.center SL2 := by
    rw [hmem (τ ^ 3) (B ^ 3) (by rw [QuotientGroup.mk_pow, hB, map_pow])]; decide
  have hAB2 : (A * B) ^ 2 ∈ Subgroup.center SL2 := by
    rw [hmem ((σ * τ) ^ 2) ((A * B) ^ 2)
      (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, hA, hB, map_pow, map_mul f σ τ])]; decide
  have t1 := tr2 A hAc hA2
  have t2 := tr3 B hBc hB3
  have t3 := tr2 (A * B) hABc hAB2
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at t3
  exact final _ _ _ _ _ _ _ _ (det2 A) (det2 B) t1 t2 (by linarith)
