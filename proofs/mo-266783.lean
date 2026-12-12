import OMAStatements.S_mo_266783

/-! An explicit two-cycle already occurs for linear polynomials in one coordinate. -/

open MvPolynomial OMA.S_mo_266783

theorem OMA.solution : type_of% @OMA.S_mo_266783.main := by
  intro K _ _ _
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have h0 : t ≠ 0 := ht.1
  have h1 : t ^ 2 + 1 ≠ 0 := by
    rw [← one_pow 2 (M := K), ← CharTwo.add_sq]
    apply pow_ne_zero
    intro h
    exact ht.2 ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _))
  let p : Fin 2 → K := fun _ => 1
  let q : Fin 2 → K := fun _ => t ^ 2
  let f : MvPolynomial (Fin 2) K := X 0 + C (t ^ 2)
  let g : MvPolynomial (Fin 2) K := C t * (X 0 + 1)
  have hf (z : Fin 2 → K) : eval z f = z 0 + t ^ 2 := by simp [f]
  have hg (z : Fin 2 → K) : eval z g = t * (z 0 + 1) := by simp [g]
  have hp : eval p f ≠ 0 := by rw [hf, add_comm]; exact h1
  have hq : eval q g ≠ 0 := by rw [hg]; exact mul_ne_zero h0 h1
  have hz : eval q f = 0 := by rw [hf]; exact CharTwo.add_self_eq_zero _
  have hw : eval p g = 0 := by rw [hg, show p 0 = 1 from rfl, CharTwo.add_self_eq_zero, mul_zero]
  refine ⟨p, q, f, g, fun _ => ⟨one_ne_zero, pow_ne_zero _ h0⟩,
    fun he => hp (he.symm ▸ hz), fun he => hp (he.symm ▸ hw), ?_, ?_, hz, hw, hp, hq⟩
  · intro z
    rw [hg, hf, hf, hf, CharTwo.sub_eq_add, CharTwo.add_sq, mul_pow,
      CharTwo.add_sq, CharTwo.add_sq]
    simp only [p, div_one, one_pow]
    ring
  · intro z
    rw [hf, hg, hg, hg, CharTwo.sub_eq_add, CharTwo.add_sq, CharTwo.add_sq,
      mul_pow, CharTwo.add_sq]
    simp only [q, one_pow]
    field_simp
    ring
