import OMAStatements.S_mo_444674

open scoped Matrix
open OMA.S_mo_444674 (systemMatrix cubic)

private def coordinates : Matrix (Fin 2) (Fin 2) ℂ := !![2, -1; 1, 1]
private def rates (t : ℂ) : Fin 2 → ℂ := ![-t, 2 * t]

private theorem coordinates_unit : IsUnit coordinates := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  change IsUnit ((2 : ℂ) * 1 - (-1) * 1)
  apply isUnit_iff_ne_zero.mpr
  norm_num

private theorem coordinates_zero (z : Fin 2 → ℂ) :
    (coordinates *ᵥ z) 0 = 2 * z 0 - z 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coordinates, sub_eq_add_neg]

private theorem coordinates_one (z : Fin 2 → ℂ) :
    (coordinates *ᵥ z) 1 = z 0 + z 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coordinates]

private theorem coordinates_exp (t : ℂ) (z : Fin 2 → ℂ) (i : Fin 2) :
    (coordinates *ᵥ (NormedSpace.exp (t • systemMatrix) *ᵥ z)) i =
      Complex.exp (rates t i) * (coordinates *ᵥ z) i := by
  have h : coordinates * (t • systemMatrix) = Matrix.diagonal (rates t) * coordinates := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        coordinates, systemMatrix, rates, smul_eq_mul] <;> ring
  have hinv : coordinates * coordinates⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp coordinates_unit)
  have hconj : coordinates * (t • systemMatrix) * coordinates⁻¹ = Matrix.diagonal (rates t) := by
    rw [h, mul_assoc, hinv, mul_one]
  have he := Matrix.exp_conj coordinates (t • systemMatrix) coordinates_unit
  rw [hconj, Matrix.exp_diagonal] at he
  have hinv' : coordinates⁻¹ * coordinates = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp coordinates_unit)
  have he' := congrArg (· * coordinates) he
  rw [mul_assoc (_ * _) coordinates⁻¹ coordinates, hinv', mul_one] at he'
  rw [Matrix.mulVec_mulVec, ← he', ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

private theorem exp_twice (t : ℂ) : Complex.exp (2 * t) = Complex.exp t ^ 2 := by
  simpa using Complex.exp_nat_mul t 2

private theorem orbit_coordinates (t : ℂ) (z : Fin 2 → ℂ) :
    let w := NormedSpace.exp (t • systemMatrix) *ᵥ z
    (2 * w 0 - w 1 = (Complex.exp t)⁻¹ * (2 * z 0 - z 1)) ∧
    (w 0 + w 1 = Complex.exp t ^ 2 * (z 0 + z 1)) := by
  dsimp only
  constructor
  · simpa [coordinates_zero, rates, Complex.exp_neg] using coordinates_exp t z 0
  · simpa [coordinates_one, rates, exp_twice] using coordinates_exp t z 1

theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ hz₀
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    change cubic (NormedSpace.exp (t • systemMatrix) *ᵥ z₀) = cubic z₀
    obtain ⟨ha, hb⟩ := orbit_coordinates t z₀
    unfold cubic
    rw [ha, hb]
    have he := inv_mul_cancel₀ (Complex.exp_ne_zero t)
    calc
      _ = ((Complex.exp t)⁻¹ * Complex.exp t)^2 * ((2 * z₀ 0 - z₀ 1)^2 * (z₀ 0 + z₀ 1)) := by ring
      _ = _ := by rw [he, one_pow, one_mul]
  · intro hz
    change cubic z = cubic z₀ at hz
    have hza : 2 * z 0 - z 1 ≠ 0 := by
      intro h
      apply hz₀
      rw [← hz, cubic, h]
      simp
    have h₀a : 2 * z₀ 0 - z₀ 1 ≠ 0 := by
      intro h
      apply hz₀
      simp [cubic, h]
    let t := Complex.log ((2 * z₀ 0 - z₀ 1) / (2 * z 0 - z 1))
    have ht : Complex.exp t = (2 * z₀ 0 - z₀ 1) / (2 * z 0 - z 1) :=
      Complex.exp_log (div_ne_zero h₀a hza)
    refine ⟨t, ?_⟩
    obtain ⟨ha, hb⟩ := orbit_coordinates t z₀
    let w := NormedSpace.exp (t • systemMatrix) *ᵥ z₀
    change 2 * w 0 - w 1 = _ at ha
    change w 0 + w 1 = _ at hb
    have ha' : 2 * w 0 - w 1 = 2 * z 0 - z 1 := by
      rw [ha, ht, inv_div, div_mul_cancel₀ _ h₀a]
    have hb' : w 0 + w 1 = z 0 + z 1 := by
      rw [hb, ht, div_pow, div_mul_eq_mul_div]
      apply (div_eq_iff (pow_ne_zero 2 hza)).2
      unfold cubic at hz
      linear_combination -hz
    change w = z
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · linear_combination (ha' + hb') / 3
    · linear_combination (2 * hb' - ha') / 3
