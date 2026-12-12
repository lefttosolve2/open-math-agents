import OMAStatements.S_mo_30176
import Mathlib

-- Credit: @pankajarm

noncomputable instance OMA.r81w1_lieRingQ : LieRing ℚ := LieRing.ofAssociativeRing

noncomputable instance OMA.r81w1_lieAlgQ : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra

theorem OMA.r81w1_rat_ne_root (p : Polynomial ℚ) (hp : p ≠ 0) : ∃ c : ℚ, p.eval c ≠ 0 := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  refine ⟨c, fun h => hc ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
  exact h

theorem OMA.r81w1_disproof_aux :
    ¬ (∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] [Module.Finite ℚ L]
      (B : L →ₗ[ℚ] L →ₗ[ℚ] ℚ),
      (∀ x y, B x y = B y x) →
      (∀ x, (∀ y, B x y = 0) → x = 0) →
      (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
      ∃ (U : Type) (_ : Ring U) (_ : Algebra ℚ U) (_ : Module.Finite ℚ U)
        (i : L →ₗ[ℚ] U),
        (∀ x y, i ⁅x, y⁆ = i x * i y - i y * i x) ∧
        ∀ (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
          (f : L →ₗ[ℚ] A),
          (∀ x y, f ⁅x, y⁆ = f x * f y - f y * f x) →
          ∃! g : U →ₐ[ℚ] A, ∀ x, g (i x) = f x) := by
  intro H
  have hlie : ∀ x y : ℚ, ⁅x, y⁆ = 0 := fun x y => by rw [Ring.lie_def, mul_comm, sub_self]
  obtain ⟨U, _, _, _, i, -, hU⟩ := H ℚ (LinearMap.mul ℚ ℚ) (fun x y => mul_comm x y)
    (fun x hx => by simpa using hx 1) (fun x y z => by simp [hlie])
  have hint : IsIntegral ℚ (i 1) := Algebra.IsIntegral.isIntegral _
  obtain ⟨c, hc⟩ := OMA.r81w1_rat_ne_root (minpoly ℚ (i 1)) (minpoly.ne_zero hint)
  obtain ⟨g, hg, -⟩ := hU ℚ (c • LinearMap.id) (fun x y => by simp [hlie, mul_comm])
  have h1 : g (i 1) = c := by simpa using hg 1
  apply hc
  have h0 : Polynomial.aeval (i 1) (minpoly ℚ (i 1)) = 0 := minpoly.aeval ℚ (i 1)
  have := congrArg (fun z => g z) h0
  simp only [map_zero] at this
  rw [← Polynomial.aeval_algHom_apply, h1] at this
  simpa [Polynomial.aeval_def] using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_30176.main) := OMA.r81w1_disproof_aux
