import OMAStatements.S_mo_69497
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε
  intro I
  letI inst : Module A k := Module.compHom k ε.toRingHom
  have hsm : ∀ (a : A) (c : k), a • c = ε a * c := fun _ _ => rfl
  have hf : ∀ (f : k →ₗ[A] A) (c : k), f c = c • f 1 := by
    intro f c
    have h1 : c = (algebraMap k A c) • (1 : k) := by
      rw [hsm, AlgHom.commutes]
      simp
    calc f c = f ((algebraMap k A c) • (1 : k)) := congrArg f h1
      _ = (algebraMap k A c) • f 1 := map_smul f _ _
      _ = algebraMap k A c * f 1 := smul_eq_mul _ _
      _ = c • f 1 := (Algebra.smul_def c (f 1)).symm
  have hmem : ∀ (f : k →ₗ[A] A), f 1 ∈ I := by
    intro f
    show ∀ a : A, a * f 1 = ε a • f 1
    intro a
    calc a * f 1 = a • f 1 := (smul_eq_mul _ _).symm
      _ = f (a • (1 : k)) := (map_smul f a 1).symm
      _ = f (ε a) := by rw [hsm, mul_one]
      _ = ε a • f 1 := hf f (ε a)
  have hI : ∀ (b : I) (a : A), a * (b : A) = ε a • (b : A) := fun b a => b.2 a
  refine ⟨{ toFun := fun f => ⟨f 1, hmem f⟩
            map_add' := ?_
            map_smul' := ?_
            invFun := fun b =>
              { toFun := fun c => c • (b : A)
                map_add' := fun x y => add_smul x y _
                map_smul' := ?_ }
            left_inv := ?_
            right_inv := ?_ }, fun f => rfl⟩
  · intro f g
    exact Subtype.ext rfl
  · intro c f
    exact Subtype.ext rfl
  · intro a c
    show (a • c) • (b : A) = a • (c • (b : A))
    rw [hsm, mul_comm, mul_smul, smul_eq_mul, ← hI b a, mul_smul_comm]
  · intro f
    apply LinearMap.ext
    intro c
    exact (hf f c).symm
  · intro b
    exact Subtype.ext (one_smul k (b : A))
