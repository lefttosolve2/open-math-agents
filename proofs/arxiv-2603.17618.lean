import OMAStatements.S_arxiv_2603_17618

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17618.main := by
  intro Q I _ product leftDiv rightDiv K _ ρ mapProduct separates
  have h_assoc : ∀ x y z, product (product x y) z = product x (product y z) := by
    intro x y z
    apply separates
    intro i
    simp only [mapProduct, mul_assoc]
  let a : Q := Classical.arbitrary Q
  obtain ⟨e, he⟩ := (leftDiv a).2 a
  have hρe : ∀ i, ρ i e = 1 := by
    intro i
    have h := congrArg (ρ i) he
    rw [mapProduct] at h
    exact mul_left_cancel (h.trans (mul_one (ρ i a)).symm)
  have h_one_mul : ∀ x, product e x = x := by
    intro x
    apply separates
    intro i
    rw [mapProduct, hρe, one_mul]
  have h_mul_one : ∀ x, product x e = x := by
    intro x
    apply separates
    intro i
    rw [mapProduct, hρe, mul_one]
  refine ⟨h_assoc, ⟨{
    mul := product
    mul_assoc := h_assoc
    one := e
    one_mul := h_one_mul
    mul_one := h_mul_one
    inv := fun x => Classical.choose ((rightDiv x).2 e)
    inv_mul_cancel := fun x => Classical.choose_spec ((rightDiv x).2 e)
  }, fun _ _ => rfl⟩⟩
