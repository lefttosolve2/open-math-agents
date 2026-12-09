import OMAStatements.S_mo_204685

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_204685.main := by
  let G := Multiplicative (ℤ × ℤ)
  let A := Matrix (Fin 2) (Fin 2) ℚ
  let ρ : G →* Aˣ := 1
  let u (g : G) : A :=
    Matrix.diagonal fun i => if i = 0 then (g.toAdd.1 : ℚ) else (g.toAdd.2 : ℚ)
  refine ⟨u, ?_, ?_⟩
  · intro s t
    change u (s * t) = u s + (ρ s : A) * u t * ((ρ s)⁻¹ : A)
    simp only [ρ, MonoidHom.one_apply, inv_one, Units.val_one, one_mul, mul_one]
    ext i j
    change (u (s * t)) i j = (u s) i j + (u t) i j
    have hst : (s * t).toAdd = s.toAdd + t.toAdd := rfl
    by_cases h : i = j
    · subst j
      by_cases hi : i = 0 <;> simp [u, hi, hst, Int.cast_add]
    · simp [u, Matrix.diagonal, h]
  · intro m hm
    rintro ⟨f, hf⟩
    let x : G := Multiplicative.ofAdd (1, 0)
    let y : G := Multiplicative.ofAdd (0, 1)
    have hsym : m • (u x ⊗ₜ[ℤ] u y) = m • (u y ⊗ₜ[ℤ] u x) := by
      calc
        _ = f y - f (x * y) + f x := by simpa using hf x y
        _ = f x - f (y * x) + f y := by rw [mul_comm x y]; abel
        _ = _ := by simpa using (hf y x).symm
    let entry (i : Fin 2) : A →ₗ[ℤ] ℚ :=
      { toFun := fun a => a i i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let probe : A ⊗[ℤ] A →ₗ[ℤ] ℚ :=
      (LinearMap.mul' ℤ ℚ).comp (TensorProduct.map (entry 0) (entry 1))
    have hprobe (B C : A) : probe (B ⊗ₜ[ℤ] C) = B 0 0 * C 1 1 := by
      simp only [probe, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
      rfl
    have h := congrArg probe hsym
    simp only [map_nsmul, hprobe] at h
    have hx : u x 0 0 = 1 := by simp [u, x]
    have hy : u y 1 1 = 1 := by simp [u, y]
    have hzero : u y 0 0 = 0 := by simp [u, y]
    rw [hx, hy, hzero, mul_one, zero_mul, nsmul_zero] at h
    rcases hm with rfl | rfl <;> norm_num at h
