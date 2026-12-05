import OMAStatements.S_mo_331136

-- Problem: Adams operation on Q-construction of fields
-- Upstream: formal-conjectures statements/mo-331136.lean:0 (declaration OMA.S_mo_331136.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_331136

theorem OMA.solution : type_of% @OMA.S_mo_331136.main := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rintro ⟨f⟩
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  let e : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let g : V ≃ₗ[ZMod 2] V :=
    { toFun := fun v => ![v 1, v 0 + v 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring
      invFun := fun v => ![v 0 + v 1, v 0]
      left_inv := fun x => by
        ext i
        fin_cases i
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [add_left_comm, h2, add_zero]
          rfl
        · simp
      right_inv := fun x => by
        ext i
        fin_cases i
        · simp
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [add_comm (x 0), add_assoc, h2, add_zero]
          rfl }
  have hg : ∀ i : Fin 3, g (point i) = point (e i) := by
    intro i
    ext j
    fin_cases i <;> fin_cases j <;> simp [g, point, e] <;> decide
  have hsum : ∀ w : St, w.val 0 + w.val 1 + w.val 2 = 0 := by
    intro w
    have hw := w.property
    simp [St, Fin.sum_univ_three] at hw
    linarith
  let shift : St → St := fun w =>
    ⟨fun i => w.val (e i), by
      simp [St, Fin.sum_univ_three, e]
      linarith [hsum w]⟩
  have hmem : ∀ w : St, w - shift w ∈ rel := fun w =>
    Submodule.subset_span ⟨g, e, w, shift w, hg, fun _ => rfl, rfl⟩
  have hall : ∀ u : St, u ∈ rel := by
    intro u
    let v₁ : St := shift u
    let v₂ : St := shift v₁
    have hcomb : (1 / 3 : ℚ) • ((2 : ℚ) • (u - v₁) + (v₁ - v₂)) ∈ rel :=
      rel.smul_mem (1 / 3 : ℚ) (rel.add_mem (rel.smul_mem (2 : ℚ) (hmem u)) (hmem v₁))
    have heq : (1 / 3 : ℚ) • ((2 : ℚ) • (u - v₁) + (v₁ - v₂)) = u := by
      apply Subtype.ext
      ext i
      have hu := hsum u
      fin_cases i <;>
        simp [v₁, v₂, shift, e] <;>
        linarith
    rwa [heq] at hcomb
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective rel (f.symm 1)
  have hz : f.symm 1 = 0 := by
    rw [← hu]
    exact (Submodule.Quotient.mk_eq_zero rel).mpr (hall u)
  have h10 : (1 : ℚ) = 0 := by
    calc
      (1 : ℚ) = f (f.symm 1) := (f.apply_symm_apply 1).symm
      _ = f 0 := by rw [hz]
      _ = 0 := map_zero f
  norm_num at h10
