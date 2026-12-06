import OMAStatements.S_arxiv_1805_12261

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E hv0 hadj_v0 hadj_v1 hadj_u1 hadj_v2 p q hpq
  let ad : A →+ A :=
    { toFun := OMA.S_arxiv_1805_12261.adjoint E
      map_zero' := by simp [OMA.S_arxiv_1805_12261.adjoint]
      map_add' := fun a b => by simp only [OMA.S_arxiv_1805_12261.adjoint]; noncomm_ring }
  have hadj_sum : ∀ f : ι → A,
      OMA.S_arxiv_1805_12261.adjoint E (∑ α : ι, f α) =
        ∑ α : ι, OMA.S_arxiv_1805_12261.adjoint E (f α) :=
    fun f => map_sum ad f Finset.univ
  have hadj_add : ∀ a b : A,
      OMA.S_arxiv_1805_12261.adjoint E (a + b) =
        OMA.S_arxiv_1805_12261.adjoint E a + OMA.S_arxiv_1805_12261.adjoint E b :=
    fun a b => ad.map_add a b
  have hadj_mul : ∀ a b : A,
      OMA.S_arxiv_1805_12261.adjoint E (a * b) =
        OMA.S_arxiv_1805_12261.adjoint E a * b + a * OMA.S_arxiv_1805_12261.adjoint E b := by
    intro a b
    simp only [OMA.S_arxiv_1805_12261.adjoint]
    noncomm_ring
  have hadj_zero : OMA.S_arxiv_1805_12261.adjoint E 0 = 0 := ad.map_zero
  rw [hadj_sum, hadj_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h_cases : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
  rcases h_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [OMA.S_arxiv_1805_12261.symmetricProduct, hadj_add, hadj_mul]
    simp only [hadj_v0, hadj_zero, zero_mul, mul_zero, zero_add, add_zero]
    simp only [hv0, hadj_v2, two_smul]
    noncomm_ring
  · simp only [OMA.S_arxiv_1805_12261.symmetricProduct, hadj_add, hadj_mul,
      hadj_v1, hadj_u1, two_smul, zero_mul, mul_zero, zero_add, add_zero]
    abel
  · simp only [OMA.S_arxiv_1805_12261.symmetricProduct, hadj_add, hadj_mul]
    simp only [hadj_v0, hadj_zero, zero_mul, mul_zero, zero_add, add_zero]
    simp only [hv0, hadj_v2, two_smul]
    noncomm_ring
