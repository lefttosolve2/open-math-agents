import OMAStatements.S_mo_320840

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_320840

theorem OMA.solution : type_of% @OMA.S_mo_320840.main := by
  intro n A diag O hO i j
  let s := simpleReflection A i
  have inv (x : Fin n → ℚ) : s (s x) = x := by
    ext k
    simp only [s, simpleReflection, diag]
    ring
  have move (x : Fin n → ℚ) (hx : x ∈ O i) : s x ∈ O i := by
    change x ∈ (O i : Set _) at hx
    change s x ∈ (O i : Set _)
    rw [hO] at hx ⊢
    exact Relation.ReflTransGen.tail hx ⟨i, rfl⟩
  have moment : (∑ x ∈ O i, s x i * s x j) = ∑ x ∈ O i, x i * x j :=
    Finset.sum_nbij' s s move move (fun x _ => inv x) (fun x _ => inv x) (fun _ _ => rfl)
  have term (x : Fin n → ℚ) : s x i * s x j = (x i)^2 * A i j - x i * x j := by
    simp only [s, simpleReflection, diag]
    ring
  simp_rw [term] at moment
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at moment
  have hw : Pi.single i (1 : ℚ) ∈ O i := by
    change Pi.single i (1 : ℚ) ∈ (↑(O i) : Set (Fin n → ℚ))
    rw [hO]
    exact Relation.ReflTransGen.refl
  have one := Finset.single_le_sum (f := fun x : Fin n → ℚ => (x i)^2)
    (fun x _ => sq_nonneg (x i)) hw
  simp only [Pi.single_eq_same, one_pow] at one
  apply (eq_div_iff (by linarith : (∑ x ∈ O i, (x i)^2) ≠ 0)).mpr
  rw [mul_comm]
  linarith
