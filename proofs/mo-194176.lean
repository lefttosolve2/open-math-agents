import OMAStatements.S_mo_194176
import Mathlib
-- Credit: @pankajarm

open Matrix ComplexOrder in
theorem OMA.svd_aux (n : ℕ) (G : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G) :
    ∃ u ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ v ∈ Matrix.unitaryGroup (Fin n) ℂ,
      ∃ d : Fin n → ℂ, u * G * v = Matrix.diagonal d := by
  have hinj : Function.Injective G.mulVec := by
    intro x y hxy
    have hd := (Matrix.isUnit_iff_isUnit_det G).mp hG
    have hH := Matrix.nonsing_inv_mul G hd
    have := congrArg (fun z => (G⁻¹).mulVec z) hxy
    simpa [Matrix.mulVec_mulVec, hH] using this
  have hP := Matrix.PosDef.conjTranspose_mul_self G hinj
  have hH := hP.1
  set W := hH.eigenvectorUnitary with hWdef
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set ev := hH.eigenvalues
  have hpos : ∀ i, 0 < ev i := hP.eigenvalues_pos
  let s : Fin n → ℂ := fun i => ((Real.sqrt (ev i) : ℝ) : ℂ)
  let t : Fin n → ℂ := fun i => ((1 / Real.sqrt (ev i) : ℝ) : ℂ)
  have hWW : (star (W : Matrix (Fin n) (Fin n) ℂ)) * (W : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self W
  let Q : Matrix (Fin n) (Fin n) ℂ := G * (W : Matrix (Fin n) (Fin n) ℂ) * diagonal t
  have hst : diagonal t * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    simp only [t, s, ← Complex.ofReal_mul]
    have := Real.sqrt_pos.mpr (hpos i)
    rw [one_div_mul_cancel this.ne']; simp
  have hQQ : star Q * Q = 1 := by
    have e1 : star Q * Q = diagonal (star t) * ((star (W : Matrix (Fin n) (Fin n) ℂ)) *
        (Gᴴ * G) * (W : Matrix (Fin n) (Fin n) ℂ)) * diagonal t := by
      simp only [Q, star_mul, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e1, hspec]
    have e2 : (star (W : Matrix (Fin n) (Fin n) ℂ)) * ((W : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (RCLike.ofReal ∘ ev) * (star (W : Matrix (Fin n) (Fin n) ℂ))) *
        (W : Matrix (Fin n) (Fin n) ℂ) = diagonal (RCLike.ofReal ∘ ev) := by
      simp only [← Matrix.mul_assoc, hWW, Matrix.one_mul]
      rw [Matrix.mul_assoc, hWW, Matrix.mul_one]
    rw [e2, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    simp only [t, Pi.star_apply, Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
    have := Real.sqrt_pos.mpr (hpos i)
    have h2 := Real.mul_self_sqrt (hpos i).le
    rw [show (RCLike.ofReal (ev i) : ℂ) = ((ev i : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    rw [show 1 / √(ev i) * ev i * (1 / √(ev i)) = ev i / (√(ev i) * √(ev i)) by field_simp]
    rw [h2, div_self (hpos i).ne']; simp
  have hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hQQ
  refine ⟨star Q, Unitary.star_mem hQ, W, W.2, s, ?_⟩
  have hGW : G * (W : Matrix (Fin n) (Fin n) ℂ) = Q * diagonal s := by
    simp only [Q, Matrix.mul_assoc, hst, Matrix.mul_one]
  rw [Matrix.mul_assoc, hGW, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_194176.main := by
  intro n g
  exact OMA.svd_aux n _ (Units.isUnit g)
