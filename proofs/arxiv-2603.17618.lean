import OMAStatements.S_arxiv_2603_17618

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17618.main := by
  classical
  intro Q I hQ product _leftDiv rightDiv K inst ρ hmap hsep
  have assoc (x y z : Q) : product (product x y) z = product x (product y z) := by
    apply hsep
    intro i
    simp only [hmap, mul_assoc]
  refine ⟨assoc, ?_⟩
  let a : Q := Classical.choice hQ
  obtain ⟨e, he⟩ := (rightDiv a).surjective a
  change product e a = a at he
  have he_one (i : I) : ρ i e = 1 := by
    apply mul_right_cancel (b := ρ i a)
    rw [← hmap, he, one_mul]
  have leftId (x : Q) : product e x = x := by
    apply hsep
    intro i
    rw [hmap, he_one, one_mul]
  let : Mul Q := ⟨product⟩
  let : One Q := ⟨e⟩
  let : Inv Q := ⟨fun x => Classical.choose ((rightDiv x).surjective e)⟩
  have leftInv (x : Q) : x⁻¹ * x = 1 := Classical.choose_spec ((rightDiv x).surjective e)
  exact ⟨Group.ofLeftAxioms assoc leftId leftInv, fun _ _ => rfl⟩
