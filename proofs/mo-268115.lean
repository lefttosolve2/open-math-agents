import OMAStatements.S_mo_268115

open scoped ComplexOrder

def OMA.cexJ : (Fin 2 → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun u := fun x => u 0 * (x : ℂ) + u 1 * (1 - (x : ℂ))
  map_add' u v := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma OMA.cexJ_apply (u : Fin 2 → ℂ) (x : ℝ) :
    OMA.cexJ u x = u 0 * (x : ℂ) + u 1 * (1 - (x : ℂ)) := rfl

lemma OMA.cexJ_inj : Function.Injective OMA.cexJ := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h0 := congrFun hu 0
  have h1 := congrFun hu 1
  rw [OMA.cexJ_apply] at h0 h1
  simp at h0 h1
  funext i
  fin_cases i
  · simpa using h1
  · simpa using h0

lemma OMA.cexExp :
    (NormedSpace.exp ((((1 : ℝ) : ℂ) * Complex.I) • Matrix.diagonal ![(0 : ℂ), 1])).mulVec ![1, 1]
      = ![1, Complex.exp Complex.I] := by
  have : (((1 : ℝ) : ℂ) * Complex.I) • Matrix.diagonal ![(0 : ℂ), 1]
      = Matrix.diagonal ![(0 : ℂ), Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [this, Matrix.exp_diagonal]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268115.main) := by
  intro h
  have hS : (Matrix.diagonal ![(0 : ℂ), 1]).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  have hu : OMA.S_mo_268115.Radial (OMA.cexJ ![1, 1]) := by
    intro x y _
    simp [OMA.cexJ_apply]
  have key := h 2 OMA.cexJ OMA.cexJ_inj _ hS _ hu 1 1 (-1) (by simp)
  rw [OMA.cexExp] at key
  simp only [OMA.cexJ_apply] at key
  have hre := congrArg Complex.re key
  simp [Complex.exp_re] at hre
  have := Real.cos_one_le
  linarith
