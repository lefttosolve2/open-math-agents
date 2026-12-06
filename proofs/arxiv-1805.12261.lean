import OMAStatements.S_arxiv_1805_12261

open OMA.S_arxiv_1805_12261

private def adjointHom {A : Type*} [Ring A] (E : A) : A →+ A where
  toFun := adjoint E
  map_zero' := by simp [adjoint]
  map_add' x y := by simp only [adjoint]; noncomm_ring

private lemma adjoint_add {A : Type*} [Ring A] (E a b : A) :
    adjoint E (a + b) = adjoint E a + adjoint E b := by
  simp only [adjoint]
  noncomm_ring

private lemma adjoint_mul {A : Type*} [Ring A] (E a b : A) :
    adjoint E (a * b) = adjoint E a * b + a * adjoint E b := by
  simp only [adjoint]
  noncomm_ring

private lemma adjoint_adjoint_mul {A : Type*} [Ring A] (E a b : A) :
    adjoint E (adjoint E (a * b)) =
      adjoint E (adjoint E a) * b + (2 : ℕ) • (adjoint E a * adjoint E b) +
        a * adjoint E (adjoint E b) := by
  rw [adjoint_mul, adjoint_add, adjoint_mul, adjoint_mul]
  rw [two_nsmul]
  abel

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E hv0 had0 had1 hu1 had2 p q hpq
  have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  have hterm : ∀ α : ι,
      adjoint E (adjoint E (symmetricProduct (v p ⁅h, rootVector α⁆)
        (v q ⁅rootVector (opposite α), h⁆))) =
      (2 : ℕ) • symmetricProduct (u p ⁅h, rootVector α⁆)
        (u q ⁅rootVector (opposite α), h⁆) := by
    intro α
    let x := ⁅h, rootVector α⁆
    let y := ⁅rootVector (opposite α), h⁆
    change adjoint E (adjoint E (v p x * v q y + v q y * v p x)) =
      (2 : ℕ) • (u p x * u q y + u q y * u p x)
    rw [adjoint_add, adjoint_add]
    rw [adjoint_adjoint_mul, adjoint_adjoint_mul]
    rcases hp_cases with rfl | rfl | rfl
    · have hq : q = 2 := by omega
      subst hq
      have ha0 : adjoint E (v 0 x) = 0 := had0 x
      have haa0 : adjoint E (adjoint E (v 0 x)) = 0 := by rw [ha0]; simp [adjoint]
      rw [haa0, ha0, hv0 x, had2 y]
      simp only [zero_mul, mul_zero, add_zero, zero_add, smul_zero, nsmul_eq_mul, Nat.cast_ofNat]
      noncomm_ring
    · have hq : q = 1 := by omega
      subst hq
      have hau1x : adjoint E (adjoint E (v 1 x)) = 0 := by rw [had1 x, hu1 x]
      have hau1y : adjoint E (adjoint E (v 1 y)) = 0 := by rw [had1 y, hu1 y]
      rw [hau1x, hau1y, had1 x, had1 y]
      simp only [zero_mul, mul_zero, zero_add, add_zero]
      rw [← smul_add]
    · have hq : q = 0 := by omega
      subst hq
      have ha0 : adjoint E (v 0 y) = 0 := had0 y
      have haa0 : adjoint E (adjoint E (v 0 y)) = 0 := by rw [ha0]; simp [adjoint]
      rw [haa0, ha0, hv0 y, had2 x]
      simp only [zero_mul, mul_zero, add_zero, zero_add, smul_zero, nsmul_eq_mul, Nat.cast_ofNat]
      noncomm_ring
  calc
    adjoint E (adjoint E (∑ α : ι,
        symmetricProduct (v p ⁅h, rootVector α⁆) (v q ⁅rootVector (opposite α), h⁆))) =
      ∑ α : ι, adjoint E (adjoint E (symmetricProduct (v p ⁅h, rootVector α⁆)
        (v q ⁅rootVector (opposite α), h⁆))) := by
        change (adjointHom E).comp (adjointHom E) (∑ α : ι, _) = _
        rw [map_sum]
        rfl
    _ = ∑ α : ι, (2 : ℕ) • symmetricProduct (u p ⁅h, rootVector α⁆)
          (u q ⁅rootVector (opposite α), h⁆) := Finset.sum_congr rfl fun α _ => hterm α
    _ = (2 : ℕ) • ∑ α : ι, symmetricProduct (u p ⁅h, rootVector α⁆)
          (u q ⁅rootVector (opposite α), h⁆) := (Finset.smul_sum).symm
