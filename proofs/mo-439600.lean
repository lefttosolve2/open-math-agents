import OMAStatements.S_mo_439600

theorem OMA.solution : type_of% @OMA.S_mo_439600.main := by
  intro htop
  let φ : GL (Fin 2) (ZMod 3) →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det
  let D : GL (Fin 2) (ZMod 3) :=
    ⟨!![(2 : ZMod 3), 0; 0, 1], !![(2 : ZMod 3), 0; 0, 1], by decide, by decide⟩
  let S : GL (Fin 2) (ZMod 3) :=
    ⟨!![(0 : ZMod 3), 1; 1, 0], !![(0 : ZMod 3), 1; 1, 0], by decide, by decide⟩
  have hker : Subgroup.center (GL (Fin 2) (ZMod 3)) ≤ φ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    have hD : g.1 * D.1 = D.1 * g.1 := congrArg Units.val (Subgroup.mem_center_iff.mp hg D).symm
    have hS : g.1 * S.1 = S.1 * g.1 := congrArg Units.val (Subgroup.mem_center_iff.mp hg S).symm
    have hb : g.1 0 1 = 0 := by
      have h01 := congrFun (congrFun hD 0) 1
      simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      have : g.1 0 1 = 2 * g.1 0 1 := by simpa using h01
      have hfin : ∀ x : ZMod 3, x = 2 * x → x = 0 := by decide
      exact hfin (g.1 0 1) this
    have hc : g.1 1 0 = 0 := by
      have h10 := congrFun (congrFun hD 1) 0
      simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h10
      have : g.1 1 0 * 2 = g.1 1 0 := by simpa using h10
      have hfin : ∀ x : ZMod 3, x * 2 = x → x = 0 := by decide
      exact hfin (g.1 1 0) this
    have had : g.1 0 0 = g.1 1 1 := by
      have h01 := congrFun (congrFun hS 0) 1
      simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      simpa using h01
    ext
    change g.1.det = 1
    rw [Matrix.det_fin_two, hb, hc, had]
    have hne : g.1.det ≠ 0 := by
      have hu : IsUnit g.1.det := (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit
      exact hu.ne_zero
    rw [Matrix.det_fin_two, hb, hc, had] at hne
    have hsq : ∀ x : ZMod 3, x * x - 0 * 0 ≠ 0 → x * x - 0 * 0 = 1 := by decide
    exact hsq (g.1 1 1) hne
  let ψ := QuotientGroup.lift (Subgroup.center (GL (Fin 2) (ZMod 3))) φ hker
  have hcomm : ∀ x ∈ commutator (GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))),
      ψ x = 1 := by
    intro x hx
    have hle : commutator (GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) ≤ ψ.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
        map_inv, map_inv]
      rw [mul_comm (ψ a) (ψ b)]
      group
    exact hle hx
  have hDmem : (QuotientGroup.mk D : GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) ∈
      commutator (GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) := by
    rw [htop]
    trivial
  have hD1 := hcomm _ hDmem
  have hDval : (ψ (QuotientGroup.mk D) : ZMod 3) = 2 := by
    change D.1.det = 2
    decide
  have h1val : (ψ (QuotientGroup.mk D) : ZMod 3) = 1 := congrArg Units.val hD1
  rw [hDval] at h1val
  exact (by decide : (2 : ZMod 3) ≠ 1) h1val
