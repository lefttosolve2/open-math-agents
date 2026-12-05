import OMAStatements.S_mo_75599
import Mathlib

/-!
A section `f` is determined by `f 1`, whose real part vanishes (it equals its own negative and
`2` is invertible in a `ℚ`-algebra). Conversely every `r` gives the section `n ↦ ⟨0, n r⟩`.
The naturality clause holds by definition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_75599.main := by
  refine ⟨fun R _ _ => ?_, fun R S _ _ _ _ φ f => rfl⟩
  have hre : ∀ f : OMA.S_mo_75599.sections R, (f.1 1).re = 0 := by
    intro f
    have h := congrArg QuadraticAlgebra.re (f.2 1)
    rw [map_neg, QuadraticAlgebra.re_star, QuadraticAlgebra.re_neg, zero_mul, add_zero] at h
    have hc : algebraMap ℚ R (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    linear_combination algebraMap ℚ R (1 / 2) * h - (f.1 1).re * hc
  let g : R → (ℤ →+ OMA.S_mo_75599.Split R) := fun r =>
    { toFun := fun n => ⟨0, (n : R) * r⟩
      map_zero' := by ext <;> simp
      map_add' := fun m n => by ext <;> simp [add_mul] }
  have hsec : ∀ r, g r ∈ OMA.S_mo_75599.sections R := by
    intro r n
    ext <;> simp [g]
  let e : OMA.S_mo_75599.sections R ≃+ R :=
    { toFun := fun f => (f.1 1).im
      invFun := fun r => ⟨g r, hsec r⟩
      left_inv := fun f => Subtype.ext (AddMonoidHom.ext_int
        (QuadraticAlgebra.ext (by simp [g, hre f]) (by simp [g])))
      right_inv := fun r => by simp [g]
      map_add' := fun _ _ => rfl }
  exact ⟨e, fun _ => rfl⟩
