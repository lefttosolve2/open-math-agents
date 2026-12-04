import OMAStatements.S_mo_268115

open OMA.S_mo_268115
open scoped ComplexOrder Matrix

def mo268115J : (Fin 2 → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun u x := u 0 + (u 1 - u 0) * (x : ℂ)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma mo268115J_injective : Function.Injective mo268115J := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  change u 0 + (u 1 - u 0) * ((0 : ℝ) : ℂ) =
    v 0 + (v 1 - v 0) * ((0 : ℝ) : ℂ) at h0
  change u 0 + (u 1 - u 0) * ((1 : ℝ) : ℂ) =
    v 0 + (v 1 - v 0) * ((1 : ℝ) : ℂ) at h1
  simp at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma mo268115_diagonal (d : Fin 2 → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (Pi.evalAlgHom ℚ (fun _ : Fin 2 => ℂ) i)
    (continuous_apply i) d

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268115.main) := by
  intro h
  let d : Fin 2 → ℂ := ![0, 1]
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d
  have hS : S.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [d]
  let u : Fin 2 → ℂ := fun _ => 1
  have hu : Radial (mo268115J u) := by
    intro x y hxy
    change (1 : ℂ) + (1 - 1) * (x : ℂ) = 1 + (1 - 1) * (y : ℂ)
    simp
  have hr := h 2 mo268115J mo268115J_injective S hS u hu Real.pi
  have hmat : ((Real.pi : ℂ) * Complex.I) • S =
      Matrix.diagonal (fun i => ((Real.pi : ℂ) * Complex.I) * d i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [S]
    · simp [S, hij]
  rw [hmat, mo268115_diagonal] at hr
  have heq := hr 1 (-1) (by simp)
  have he : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := by
    exact Complex.exp_pi_mul_I
  simp [mo268115J, Matrix.diagonal, u, d, he] at heq
  norm_num at heq
