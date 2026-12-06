import OMAStatements.S_mo_69497

theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε
  dsimp only
  let _ : Module A k := Module.compHom k ε.toRingHom
  let I : Submodule k A :=
    { carrier := {b | ∀ a : A, a * b = ε a • b}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy a
        exact (mul_add a x y).trans ((congrArg₂ (· + ·) (hx a) (hy a)).trans (smul_add _ _ _).symm)
      smul_mem' := by
        intro c x hx a
        rw [Algebra.mul_smul_comm, hx a, smul_comm c (ε a)] }
  have hf_smul : ∀ (f : k →ₗ[A] A) (c : k), f c = c • f 1 := by
    intro f c
    have hc : (algebraMap k A c) • (1 : k) = c := by
      change ε (algebraMap k A c) * (1 : k) = c
      simp [ε.commutes]
    calc
      f c = f ((algebraMap k A c) • (1 : k)) := by rw [hc]
      _ = (algebraMap k A c) • f 1 := f.map_smul (algebraMap k A c) 1
      _ = c • f 1 := by rw [algebraMap_smul]
  let E : (k →ₗ[A] A) ≃ₗ[k] I :=
    { toFun := fun f =>
        ⟨f 1, fun a => by
          have ha : a • (1 : k) = ε a := by
            change ε a * (1 : k) = ε a
            rw [mul_one]
          calc
            a * f 1 = a • f 1 := rfl
            _ = f (a • (1 : k)) := (f.map_smul a 1).symm
            _ = f (ε a) := by rw [ha]
            _ = ε a • f 1 := hf_smul f (ε a)⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      invFun := fun b =>
        { toFun := fun c => c • b.1
          map_add' := fun c₁ c₂ => add_smul c₁ c₂ b.1
          map_smul' := fun a c => by
            change (ε a * c) • b.1 = a * (c • b.1)
            rw [Algebra.mul_smul_comm, b.2 a, smul_smul, mul_comm] }
      left_inv := fun f => by
        ext c
        exact (hf_smul f c).symm
      right_inv := fun b => by
        apply Subtype.ext
        exact one_smul k b.1 }
  exact ⟨E, fun _ => rfl⟩
