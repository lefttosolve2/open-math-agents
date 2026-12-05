import OMAStatements.S_mo_457964

open MonoidAlgebra in
theorem OMA.fc_eq {k G : Type} [Field k] [Group G] (f e : MonoidAlgebra k G) :
    OMA.S_mo_457964.fourierCoordinate f e = f * e := by
  unfold OMA.S_mo_457964.fourierCoordinate
  conv_rhs => rw [← sum_coeff_single f]
  rw [Finsupp.sum_mul]

noncomputable def OMA.mkBlock {k G : Type} [Field k] [Group G] (e f : MonoidAlgebra k G) (h : e * e = e) :
    OMA.S_mo_457964.block e := ⟨f * e, by rw [mul_assoc, h]⟩

theorem OMA.solution : type_of% @OMA.S_mo_457964.main := by
  intro k G ι _ _ _ _ p _ _ _ e hc hid _ horth hsum
  classical
  have hv : ∀ (v : ∀ i, OMA.S_mo_457964.block (e i)) i, (∑ j, (v j).val) * e i = (v i).val := by
    intro v i
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact (v i).2
    · intro j _ hj
      rw [← (v j).2, mul_assoc, horth j i hj, mul_zero]
    · simp
  refine ⟨{ toFun := fun f i => OMA.mkBlock (e i) f (hid i)
            invFun := fun v => ∑ i, (v i).val
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_, ?_⟩
  · intro f
    show ∑ i, f * e i = f
    rw [← Finset.mul_sum, hsum, mul_one]
  · intro v
    funext i
    apply Subtype.ext
    exact hv v i
  · intro f i
    show f * e i = _
    rw [OMA.fc_eq]
  · intro v; rfl
  · intro f g i
    show f * g * e i = (f * e i) * (g * e i)
    rw [mul_assoc f (e i), ← mul_assoc (e i) g, hc i g, mul_assoc g, hid, mul_assoc]
