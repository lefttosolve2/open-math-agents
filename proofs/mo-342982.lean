import OMAStatements.S_mo_342982

open OMA.S_mo_342982 in
theorem OMA.solution : type_of% @OMA.S_mo_342982.main := by
  intro n hn f hf _ x t
  have hd : ∀ p : ℝ × ℝ, DifferentiableAt ℝ f p := fun p =>
    (hf p (Set.mem_univ p)).differentiableAt
  have hx : DifferentiableAt ℝ (fun y => f (y, t)) x :=
    (hd (x, t)).comp x ((differentiableAt_id).prodMk (differentiableAt_const t))
  have ht : DifferentiableAt ℝ (fun s => f (x, s)) t :=
    (hd (x, t)).comp t ((differentiableAt_const x).prodMk differentiableAt_id)
  set a := deriv (fun y => f (y, t)) x
  set b := deriv (fun s => f (x, s)) t
  let r10 : Ord n := ⟨((⟨1, by omega⟩ : Fin (n + 1)), (0 : Fin (n + 1))), by simp; omega⟩
  let r01 : Ord n := ⟨((0 : Fin (n + 1)), (⟨1, by omega⟩ : Fin (n + 1))), by simp; omega⟩
  set M : Matrix (Ord n) (Ord n) ℝ := Matrix.of fun (r c : Ord n) =>
    iteratedDeriv r.1.1.val
      (fun y => iteratedDeriv r.1.2.val
        (fun s => f (y, s) ^ ((Fintype.equivFin (Ord n) c : ℕ) + 1)) t) x with hM
  have h10 : ∀ c, M r10 c =
      ((Fintype.equivFin (Ord n) c : ℕ) + 1 : ℕ) * f (x, t) ^ (Fintype.equivFin (Ord n) c : ℕ)
        * a := by
    intro c
    simp only [hM, Matrix.of_apply, r10, Fin.val_zero, iteratedDeriv_zero, iteratedDeriv_one]
    rw [(hx.hasDerivAt.fun_pow _).deriv]
    simp only [Nat.add_sub_cancel]
    push_cast; ring
  have h01 : ∀ c, M r01 c =
      ((Fintype.equivFin (Ord n) c : ℕ) + 1 : ℕ) * f (x, t) ^ (Fintype.equivFin (Ord n) c : ℕ)
        * b := by
    intro c
    simp only [hM, Matrix.of_apply, r01, Fin.val_zero, iteratedDeriv_zero, iteratedDeriv_one]
    rw [(ht.hasDerivAt.fun_pow _).deriv]
    simp only [Nat.add_sub_cancel]
    push_cast; ring
  show M.det = 0
  by_cases ha : a = 0
  · exact Matrix.det_eq_zero_of_row_eq_zero r10 (fun c => by rw [h10, ha, mul_zero])
  · have hne : r01 ≠ r10 := by
      intro h
      have := congrArg (fun r : Ord n => r.1.1.val) h
      simp [r01, r10] at this
    rw [← Matrix.det_updateRow_add_smul_self M hne (-(b / a))]
    apply Matrix.det_eq_zero_of_row_eq_zero r01
    intro c
    rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, h01, h10, smul_eq_mul]
    field_simp
    ring
