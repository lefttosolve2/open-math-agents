import OMAStatements.S_mo_248275

open OMA.S_mo_248275 in
theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  obtain ⟨T, hT⟩ : ∃ T : Subalgebra K (Matrix (Fin 2) (Fin 2) K), ∀ M, M ∈ T ↔ M 0 1 = 0 :=
    ⟨{ carrier := {M | M 0 1 = 0}
       mul_mem' := fun {a b} ha hb => by
         simp only [Set.mem_setOf_eq] at *
         simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
       add_mem' := fun {a b} ha hb => by
         simp only [Set.mem_setOf_eq] at *
         simp [ha, hb]
       algebraMap_mem' := fun r => by
         simp [Matrix.algebraMap_matrix_apply] }, fun M => Iff.rfl⟩
  have h01 : ∀ x : T, x.1 0 1 = 0 := fun x => (hT x.1).mp x.2
  have hmul : ∀ (x y : T) (i j : Fin 2),
      (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j := by
    intro x y i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hzero : ∀ i j : Fin 2, (0 : T).1 i j = 0 := fun i j => rfl
  have hext : ∀ x y : T, (∀ i j, x.1 i j = y.1 i j) → x = y :=
    fun x y h => Subtype.ext (Matrix.ext h)
  obtain ⟨I, hI⟩ : ∃ I : Submodule K T, ∀ x, x ∈ I ↔ x.1 1 1 = 0 :=
    ⟨{ carrier := {x | x.1 1 1 = 0}
       add_mem' := fun {a b} ha hb => by
         simp only [Set.mem_setOf_eq] at *
         simp [ha, hb]
       zero_mem' := rfl
       smul_mem' := fun c x hx => by
         simp only [Set.mem_setOf_eq] at *
         simp [hx] }, fun x => Iff.rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Submodule K T, ∀ x, x ∈ J ↔ x.1 0 0 = 0 :=
    ⟨{ carrier := {x | x.1 0 0 = 0}
       add_mem' := fun {a b} ha hb => by
         simp only [Set.mem_setOf_eq] at *
         simp [ha, hb]
       zero_mem' := rfl
       smul_mem' := fun c x hx => by
         simp only [Set.mem_setOf_eq] at *
         simp [hx] }, fun x => Iff.rfl⟩
  let e11 : T := ⟨!![1, 0; 0, 0], (hT _).mpr rfl⟩
  let e22 : T := ⟨!![0, 0; 0, 1], (hT _).mpr rfl⟩
  let e21 : T := ⟨!![0, 0; 1, 0], (hT _).mpr rfl⟩
  have e11I : e11 ∈ I := (hI _).mpr rfl
  have e22J : e22 ∈ J := (hJ _).mpr rfl
  have hIts : IsTwoSided I := by
    intro a x hx
    rw [hI] at hx
    rw [hI, hI, hmul, hmul, hx, h01, h01]
    simp
  have hJts : IsTwoSided J := by
    intro a x hx
    rw [hJ] at hx
    rw [hJ, hJ, hmul, hmul, hx, h01, h01]
    simp
  refine ⟨T, inferInstance, inferInstance, I, J, hIts, hJts, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact Submodule.mul_le.mpr fun m _ n hn => (hIts m n hn).1
    · intro x hx
      have hx' := (hI x).mp hx
      have : x = x * e11 := hext _ _ fun i j => by
        rw [hmul]
        fin_cases i <;> fin_cases j <;> simp [e11, h01, hx']
      rw [this]
      exact Submodule.mul_mem_mul hx e11I
  · apply le_antisymm
    · exact Submodule.mul_le.mpr fun m _ n hn => (hJts m n hn).1
    · intro x hx
      have hx' := (hJ x).mp hx
      have : x = e22 * x := hext _ _ fun i j => by
        rw [hmul]
        fin_cases i <;> fin_cases j <;> simp [e22, h01, hx']
      rw [this]
      exact Submodule.mul_mem_mul e22J hx
  · rw [eq_bot_iff]
    refine Submodule.mul_le.mpr fun m hm n hn => (Submodule.mem_bot K).mpr ?_
    have hm' := (hI m).mp hm
    have hn' := (hJ n).mp hn
    exact hext _ _ fun i j => by
      rw [hmul, hzero]
      fin_cases i <;> fin_cases j <;> simp [h01, hm', hn']
  · apply le_antisymm
    · exact Submodule.mul_le.mpr fun n hn m hm => ⟨(hIts n m hm).1, (hJts m n hn).2⟩
    · rintro x ⟨hxI, hxJ⟩
      have hx1 := (hI x).mp hxI
      have : x = x * e11 := hext _ _ fun i j => by
        rw [hmul]
        fin_cases i <;> fin_cases j <;> simp [e11, h01, hx1]
      rw [this]
      exact Submodule.mul_mem_mul hxJ e11I
  · intro h
    have hmem : e21 ∈ I ⊓ J := ⟨(hI _).mpr rfl, (hJ _).mpr rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    have := congrArg (fun x : T => x.1 1 0) hmem
    simp [e21, hzero] at this
  · rw [eq_bot_iff]
    refine Submodule.mul_le.mpr fun m hm n hn => (Submodule.mem_bot K).mpr ?_
    have hm1 := (hI m).mp hm.1
    have hn0 := (hJ n).mp hn.2
    exact hext _ _ fun i j => by
      rw [hmul, hzero]
      fin_cases i <;> fin_cases j <;> simp [h01, hm1, hn0]
