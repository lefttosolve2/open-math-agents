import OMAStatements.S_mo_303976
open OMA.S_mo_303976
open Matrix
namespace OMAAux_S_mo_303976
open Matrix
theorem main_aux : ¬ (∀ (n : ℕ) (K E F : Type) [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [FiniteDimensional K E] [FiniteDimensional K F] (e : E →ₐ[K] M n K) (f : F →ₐ[K] M n K), aut (Set.range e) ⊔ aut (Set.range f) = aut (Set.range e ∩ Set.range f)) := by
  intro h
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,2]
  let J' : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,1/2]
  have hJ : J * J' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, J', Matrix.mul_apply, Fin.sum_univ_two]
  have hJ' : J' * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, J', Matrix.mul_apply, Fin.sum_univ_two]
  let e : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := Algebra.leftMulMatrix Complex.basisOneI
  let f : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun z => J * e z * J'
      map_one' := by rw [map_one, mul_one, hJ]
      map_mul' := fun a b => by
        rw [map_mul]
        have : J * e a * J' * (J * e b * J') = J * e a * (J' * J) * e b * J' := by
          simp only [Matrix.mul_assoc]
        rw [this, hJ', Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      map_zero' := by rw [map_zero, mul_zero, zero_mul]
      map_add' := fun a b => by rw [map_add, mul_add, add_mul]
      commutes' := fun r => by
        rw [e.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hJ] }
  have he : ∀ z : ℂ, e z = !![z.re, -z.im; z.im, z.re] := fun z => Algebra.leftMulMatrix_complex z
  have hf : ∀ z : ℂ, f z = !![z.re, -z.im/2; 2*z.im, z.re] := by
    intro z
    show J * e z * J' = _
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, J', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have key := h 2 ℝ ℂ ℂ e f
  let P : Subgroup (M 2 ℝ)ˣ :=
    { carrier := {g | 0 < (g : M 2 ℝ).det}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        show 0 < ((a * b : (M 2 ℝ)ˣ) : M 2 ℝ).det
        rw [Units.val_mul, det_mul]
        exact mul_pos ha hb
      inv_mem' := fun {a} ha => by
        show 0 < ((a⁻¹ : (M 2 ℝ)ˣ) : M 2 ℝ).det
        have h1 : (a : M 2 ℝ).det * ((a⁻¹ : (M 2 ℝ)ˣ) : M 2 ℝ).det = 1 := by
          rw [← det_mul, Units.mul_inv, det_one]
        exact pos_of_mul_pos_right (h1 ▸ one_pos) (le_of_lt ha) }
  have hne : ∀ g : (M 2 ℝ)ˣ, (g : M 2 ℝ).det ≠ 0 := by
    intro g
    exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have h1 : aut (Set.range e) ≤ P := by
    intro g hg
    have c := (hg (e Complex.I) ⟨_, rfl⟩).eq
    rw [he] at c
    have c00 := congrFun (congrFun c 0) 0
    have c01 := congrFun (congrFun c 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at c00 c01
    show 0 < (g : M 2 ℝ).det
    refine lt_of_le_of_ne ?_ (hne g).symm
    rw [det_fin_two]
    have e1 : (g : M 2 ℝ) 1 0 = -(g : M 2 ℝ) 0 1 := by linarith
    have e2 : (g : M 2 ℝ) 1 1 = (g : M 2 ℝ) 0 0 := by linarith
    rw [e1, e2]
    nlinarith [sq_nonneg ((g : M 2 ℝ) 0 0), sq_nonneg ((g : M 2 ℝ) 0 1)]
  have h2 : aut (Set.range f) ≤ P := by
    intro g hg
    have c := (hg (f Complex.I) ⟨_, rfl⟩).eq
    rw [hf] at c
    have c00 := congrFun (congrFun c 0) 0
    have c01 := congrFun (congrFun c 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at c00 c01
    show 0 < (g : M 2 ℝ).det
    refine lt_of_le_of_ne ?_ (hne g).symm
    rw [det_fin_two]
    have e1 : (g : M 2 ℝ) 1 0 = -4 * (g : M 2 ℝ) 0 1 := by linarith
    have e2 : (g : M 2 ℝ) 1 1 = (g : M 2 ℝ) 0 0 := by linarith
    rw [e1, e2]
    nlinarith [sq_nonneg ((g : M 2 ℝ) 0 0), sq_nonneg ((g : M 2 ℝ) 0 1)]
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
  have hN : N * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  let g : (M 2 ℝ)ˣ := ⟨N, N, hN, hN⟩
  have hg : g ∈ aut (Set.range e ∩ Set.range f) := by
    rintro x ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
    rw [he, hf] at hw
    have a01 := congrFun (congrFun hw 0) 1
    have a10 := congrFun (congrFun hw 1) 0
    simp at a01 a10
    have hz : z.im = 0 := by linarith
    show N * e z = e z * N
    rw [he, hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← key] at hg
  have hP : g ∈ P := (sup_le h1 h2) hg
  have : 0 < N.det := hP
  rw [det_fin_two] at this
  norm_num [N] at this
end OMAAux_S_mo_303976

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303976.main) := by exact @OMAAux_S_mo_303976.main_aux
