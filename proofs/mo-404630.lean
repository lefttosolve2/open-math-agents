import OMAStatements.S_mo_404630

open CategoryTheory OMA.S_mo_404630 in
theorem OMA.solution : type_of% @OMA.S_mo_404630.main := by
  classical
  rintro ⟨m,faith,surj⟩
  letI := faith
  obtain ⟨u,hu⟩ := surj (fun i => 𝟙 (m i))
  obtain ⟨i,hi⟩ := u.support.exists_notMem
  have empty : 𝟙 (m i) = 0 := (congrFun hu i).symm.trans (DFinsupp.notMem_support_iff.mp hi)
  let V : Families := fun _ => ModuleCat.of ℚ ℚ
  let P : V ⟶ V := fun j => if j=i then 𝟙 _ else 0
  let Z : V ⟶ V := fun _ => 0
  have eq : P = Z := by
    apply (coyoneda.obj (Opposite.op m)).map_injective
    apply ConcreteCategory.hom_ext
    intro h
    change h ≫ P = h ≫ Z
    funext j
    change h j ≫ (if j=i then 𝟙 _ else 0) = h j ≫ 0
    by_cases hj : j=i
    · subst j
      have hz : h i = 0 := by
        calc
          h i = 𝟙 (m i) ≫ h i := (Category.id_comp _).symm
          _ = 0 := by rw [empty]; simp
      simp [hz]
    · simp [hj]
  have impossible : (𝟙 (ModuleCat.of ℚ ℚ)) = 0 := by simpa [P,Z] using congrFun eq i
  have no := congrArg (fun v : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => v (1:ℚ)) impossible
  exact (one_ne_zero : (1:ℚ) ≠ 0) no
