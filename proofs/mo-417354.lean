import OMAStatements.S_mo_417354

/-! A unipotent representation of the additive group of the field with four elements
has all traces equal to 2, but cannot be conjugated into matrices over the prime field. -/

namespace OMA.MO417354P

abbrev F := GaloisField 2 2

noncomputable def U (s : F) : Matrix (Fin 2) (Fin 2) F := !![1, s; 0, 1]

theorem U_mul (a b : F) : U a * U b = U (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]; ring

noncomputable def ρ : Multiplicative F →* Matrix.GeneralLinearGroup (Fin 2) F where
  toFun s := ⟨U s.toAdd, U (-s.toAdd), by rw [U_mul]; simp [U]; exact Matrix.one_fin_two.symm,
    by rw [U_mul]; simp [U]; exact Matrix.one_fin_two.symm⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  map_mul' a b := by
    ext i j
    simp only [Units.val_mul]
    rw [U_mul]
    rfl

theorem exists_t : ∃ t : F, t ≠ 0 ∧ t ≠ 1 := by
  by_contra hc
  push Not at hc
  have hs : Function.Surjective (fun b : Bool => if b then (1 : F) else 0) := by
    intro t
    by_cases h0 : t = 0
    · exact ⟨false, by simp [h0]⟩
    · exact ⟨true, by simp [hc t h0]⟩
  have h1 := Nat.card_le_card_of_surjective _ hs
  rw [GaloisField.card 2 2 (by norm_num)] at h1
  simp at h1

end OMA.MO417354P

open OMA.MO417354P in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417354.main) := by
  intro h
  let K : Subfield F := (algebraMap (ZMod 2) F).fieldRange
  have hK : ∀ y ∈ K, y = 0 ∨ y = 1 := by
    intro y hy
    obtain ⟨z, rfl⟩ := RingHom.mem_fieldRange.1 hy
    rcases (show z = 0 ∨ z = 1 by fin_cases z; exacts [Or.inl rfl, Or.inr rfl]) with rfl | rfl
    · left; exact map_zero _
    · right; exact map_one _
  obtain ⟨t, ht0, ht1⟩ := exists_t
  have htK : t ∉ K := fun hm => (hK t hm).elim ht0 ht1
  obtain ⟨g, hg⟩ := h (Multiplicative F) F K inferInstance 2 ρ (by
    intro x
    have : Matrix.trace ((ρ x : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
        = 1 + 1 := by
      simp [ρ, U, Matrix.trace_fin_two]
    rw [this]
    exact K.add_mem K.one_mem K.one_mem)
  set A : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F)
  set B : Matrix (Fin 2) (Fin 2) F := ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F)
  have hAB : A * B = 1 := by
    simp only [A, B, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hBA : B * A = 1 := by
    simp only [A, B, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let E : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
  have hU : ∀ s : F, U s = 1 + s • E := by
    intro s; ext i j; fin_cases i <;> fin_cases j <;> simp [U, E]
  set M := A * E * B
  have hconj : ∀ s : F, ((g * ρ (Multiplicative.ofAdd s) * g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = 1 + s • M := by
    intro s
    simp only [Units.val_mul]
    change A * U s * B = _
    rw [hU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hAB, Matrix.mul_smul, Matrix.smul_mul]
  have hM0 : M ≠ 0 := by
    intro hM
    have : B * M * A = E := by
      simp only [M, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
      rw [Matrix.mul_assoc, hBA, Matrix.mul_one]
    rw [hM] at this
    simp at this
    have := congrFun (congrFun this 0) 1
    simp [E] at this
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hM0 (Matrix.ext hc)
  have h1 := hg (Multiplicative.ofAdd 1) i j
  have h2 := hg (Multiplicative.ofAdd t) i j
  rw [hconj] at h1 h2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] at h1 h2
  have hI : (1 : Matrix (Fin 2) (Fin 2) F) i j ∈ K := by
    by_cases hij' : i = j
    · rw [hij', Matrix.one_apply_eq]; exact K.one_mem
    · simp [Matrix.one_apply_ne hij', K.zero_mem]
  have hm : M i j ∈ K := by
    have := K.sub_mem h1 hI
    simpa using this
  have htm : t * M i j ∈ K := by
    have := K.sub_mem h2 hI
    simpa using this
  apply htK
  have := K.mul_mem htm (K.inv_mem hm)
  rwa [mul_assoc, mul_inv_cancel₀ hij, mul_one] at this
