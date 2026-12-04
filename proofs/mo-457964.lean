import OMAStatements.S_mo_457964

open OMA.S_mo_457964 in
theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  classical
  intro k G ι _ _ _ _ p _ _ _ e hcentral hidem _ horth hone
  let proj (x : MonoidAlgebra k G) (i : ι) : block (e i) :=
    ⟨x * e i, by rw [mul_assoc, hidem]⟩
  let F : MonoidAlgebra k G ≃ (∀ i, block (e i)) :=
    { toFun := proj
      invFun := fun v => ∑ i, (v i).val
      left_inv := fun x => by simp [proj, ← Finset.mul_sum, hone]
      right_inv := fun v => by
        funext j
        apply Subtype.ext
        change (∑ i, (v i).val) * e j = (v j).val
        rw [Finset.sum_mul, Finset.sum_eq_single j]
        · exact (v j).property
        · intro i _ hij
          calc (v i).val * e j = ((v i).val * e i) * e j := by rw [(v i).property]
               _ = 0 := by rw [mul_assoc, horth i j hij, mul_zero]
        · simp }
  refine ⟨F, ?_, fun _ => rfl, ?_⟩
  · intro f i
    change f * e i = f.coeff.sum _
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    simp [Finsupp.sum, Finset.sum_mul]
  · intro f g i
    change (f * g) * e i = (f * e i) * (g * e i)
    simp only [mul_assoc, ← hcentral i g, ← mul_assoc (e i) (e i), hidem]
