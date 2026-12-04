import OMAStatements.S_mo_414289

namespace OMA.X_mo_414289
open OMA.S_mo_414289

abbrev G := Multiplicative (ZMod 3)
abbrev Agrp := MonoidAlgebra ℚ G

instance : Algebra.FiniteType ℚ Agrp := inferInstance

theorem cube_one (x : ℚ) (h : x ^ 3 = 1) : x = 1 := by
  have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · nlinarith [sq_nonneg (x + 1/2)]

theorem algQ (f g : ℚ →ₐ[ℚ] ℚ) : f = g := by
  ext

theorem pts_sub : Subsingleton (Pts Agrp) := by
  constructor
  show ∀ f g : Agrp →ₐ[ℚ] ℚ, f = g
  intro f g
  refine MonoidAlgebra.algHom_ext (fun x => ?_) (algQ _ _)
  have hx : x ^ 3 = 1 := by
    have : ∀ y : G, y ^ 3 = 1 := by decide
    exact this x
  have key : ∀ φ : Agrp →ₐ[ℚ] ℚ, φ (MonoidAlgebra.of ℚ G x) = 1 := by
    intro φ
    apply cube_one
    rw [← map_pow, ← map_pow (MonoidAlgebra.of ℚ G), hx, map_one, map_one]
  simp only [MonoidAlgebra.of_apply] at key
  rw [key f, key g]

theorem pts_ne : Nonempty (Pts Agrp) := ⟨Bialgebra.counitAlgHom ℚ Agrp⟩

theorem ptsQ_sub : Subsingleton (Pts ℚ) := by
  constructor
  show ∀ f g : ℚ →ₐ[ℚ] ℚ, f = g
  exact algQ

theorem ptsQ_ne : Nonempty (Pts ℚ) := ⟨AlgHom.id ℚ ℚ⟩

noncomputable def iso : Pts Agrp ≃* Pts ℚ :=
  haveI := pts_sub
  haveI := ptsQ_sub
  { toFun := fun _ => ptsQ_ne.some
    invFun := fun _ => pts_ne.some
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _
    map_mul' := fun _ _ => Subsingleton.elim _ _ }

theorem finrank_A : Module.finrank ℚ Agrp = 3 := by
  rw [(MonoidAlgebra.coeffLinearEquiv ℚ : Agrp ≃ₗ[ℚ] (G →₀ ℚ)).finrank_eq,
    Module.finrank_finsupp_self]
  rfl

end OMA.X_mo_414289

open OMA.X_mo_414289 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414289.main) := by
  intro h
  obtain ⟨e⟩ := h Agrp ℚ ⟨iso⟩
  have := e.toLinearEquiv.finrank_eq
  rw [finrank_A, Module.finrank_self] at this
  norm_num at this
