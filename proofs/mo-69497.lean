import OMAStatements.S_mo_69497

-- Problem: Geometric interpretation of integrals of coordinate rings
-- Upstream: formal-conjectures statements/mo-69497.lean:0 (declaration OMA.S_mo_69497.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε
  let _ : Module A k := Module.compHom k ε.toRingHom
  intro I
  have hs : ∀ (a : A) (c : k), a • c = ε a * c := fun a c => rfl
  have key : ∀ (f : k →ₗ[A] A) (c : k), f c = c • f 1 := by
    intro f c
    calc f c = f ((algebraMap k A c) • (1 : k)) := by rw [hs]; simp
      _ = c • f 1 := by rw [f.map_smul, smul_eq_mul, Algebra.smul_def]
  have mem : ∀ f : k →ₗ[A] A, f 1 ∈ I := by
    intro f
    show ∀ a : A, a * f 1 = ε a • f 1
    intro a
    rw [← smul_eq_mul, ← f.map_smul, hs, mul_one, key]
  have mem' : ∀ b : I, ∀ a : A, a * (b : A) = ε a • (b : A) := fun b => b.2
  let G : I → (k →ₗ[A] A) := fun b =>
    { toFun := fun c => c • (b : A)
      map_add' := fun x y => add_smul x y _
      map_smul' := by
        intro a c
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hs, mul_smul, smul_comm (ε a) c, ← mem' b a, Algebra.mul_smul_comm] }
  refine ⟨{ toFun := fun f => ⟨f 1, mem f⟩
            map_add' := fun f g => rfl
            map_smul' := fun c f => rfl
            invFun := G
            left_inv := ?_
            right_inv := ?_ }, fun f => rfl⟩
  · intro f
    ext c
    show c • f 1 = f c
    exact (key f c).symm
  · intro b
    apply Subtype.ext
    show (1 : k) • (b : A) = b
    rw [one_smul]
