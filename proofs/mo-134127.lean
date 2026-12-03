import OMAStatements.S_mo_134127

open Matrix OMA.S_mo_134127

private lemma shift (x : V) :
    OMA.S_mo_134127.J.mulVec x = ![x 1, x 2, 0] := by
  ext i
  fin_cases i <;> simp [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma eigen (x : V) : (∃ c : ℂ, OMA.S_mo_134127.J.mulVec x = c • x) ↔ x ∈ axis := by
  rw [shift]
  constructor
  · rintro ⟨c, h⟩
    have h1 : x 1 = c * x 0 := by
      simpa only [Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul] using congrFun h (0 : Fin 3)
    have h2 : x 2 = c * x 1 := by
      simpa only [Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul] using congrFun h (1 : Fin 3)
    have h3 : 0 = c * x 2 := by
      simpa [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] using congrFun h (2 : Fin 3)
    by_cases hc : c = 0
    · exact ⟨by simpa [hc] using h1, by simpa [hc] using h2⟩
    · have hx2 : x 2 = 0 := (mul_eq_zero.mp h3.symm).resolve_left hc
      have hx1 : x 1 = 0 :=
        (mul_eq_zero.mp (h2.symm.trans hx2)).resolve_left hc
      exact ⟨hx1, hx2⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp [hx1, hx2, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma joint (T : M) (h : T * OMA.S_mo_134127.J = OMA.S_mo_134127.J * T)
    (h' : T * OMA.S_mo_134127.J.conjTranspose = OMA.S_mo_134127.J.conjTranspose * T) :
    ∃ c : ℂ, T = c • (1 : M) := by
  have entry (i j : Fin 3) := congrArg (fun A : M => A i j) h
  have entry' (i j : Fin 3) := congrArg (fun A : M => A i j) h'
  have e10 : T 1 0 = 0 := by
    simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using (entry 0 0).symm
  have e20 : T 2 0 = 0 := by
    simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using (entry 1 0).symm
  have e21 : T 2 1 = 0 := by
    simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e10] using (entry 1 1).symm
  have e11 : T 1 1 = T 0 0 := by
    simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using (entry 0 1).symm
  have e22 : T 2 2 = T 0 0 := by
    simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e11] using (entry 1 2).symm
  have e01 : T 0 1 = 0 := by
    simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using entry' 0 0
  have e02 : T 0 2 = 0 := by
    simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using entry' 0 1
  have e12 : T 1 2 = 0 := by
    simpa [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e01] using (entry 0 2).symm
  refine ⟨T 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, e10, e20, e21, e11, e22, e01, e02, e12] <;>
    first | exact e02 | exact e12 | exact e20 | exact e21 | exact e22

theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  refine ⟨eigen, joint, ?_⟩
  let W : Submodule ℂ V :=
    { carrier := {x | x 2 = 0}
      zero_mem' := rfl
      add_mem' := by
        intro x y hx hy
        change x 2 = 0 at hx
        change y 2 = 0 at hy
        change x 2 + y 2 = 0
        simp [hx, hy]
      smul_mem' := by
        intro c x hx
        change x 2 = 0 at hx
        change c * x 2 = 0
        simp [hx] }
  have e₂ : (![0, 1, 0] : V) 2 = 0 := rfl
  have e₁ : (![0, 1, 0] : V) 1 = 1 := rfl
  have e₃ : (![0, 0, 1] : V) 2 = 1 := rfl
  refine ⟨W, Set.ssubset_iff_exists.mpr ⟨fun _ hx => hx.2, ?_⟩,
    Set.ssubset_iff_exists.mpr ⟨Set.subset_univ _, ?_⟩, ?_⟩
  · refine ⟨![0, 1, 0], e₂, fun h => ?_⟩
    exact one_ne_zero (e₁.symm.trans h.1)
  · refine ⟨![0, 0, 1], Set.mem_univ _, fun h => ?_⟩
    exact one_ne_zero (e₃.symm.trans h)
  · intro x _
    change (OMA.S_mo_134127.J.mulVec x) 2 = 0
    rw [shift]
    rfl
