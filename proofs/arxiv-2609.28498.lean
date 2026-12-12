import OMAStatements.S_arxiv_2609_28498

open OMA.S_arxiv_2609_28498
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  let p : Coord := ![r, s, ρ, a]
  let f : Coord → Coord := fun q => q 0 • x (q 1) - q 2 • y (q 3)
  have hproj (j : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) j p
  have hx' : HasDerivAt x t (p 1) := hx
  have hy' : HasDerivAt y u (p 3) := hy
  have hdx := hx'.hasFDerivAt.comp p (hproj 1)
  have hdy := hy'.hasFDerivAt.comp p (hproj 3)
  have hf : HasFDerivAt f _ p := ((hproj 0).smul hdx).sub ((hproj 2).smul hdy)
  have happly (q : Coord) (i : Fin 4) :
      fderiv ℝ f p q i = (r * (q 1 * t i) + q 0 * x s i) -
        (ρ * (q 3 * u i) + q 2 * y a i) := by
    rw [hf.fderiv]
    rfl
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![x s, t, y a, u]
  let w : Fin 4 → ℝ := ![1, r, -1, -ρ]
  let J := (fderiv ℝ f p).toLinearMap.toMatrix (Pi.basisFun ℝ (Fin 4))
    (Pi.basisFun ℝ (Fin 4))
  have hJ : J.transpose = Matrix.of (fun j i => w j * A j i) := by
    apply Matrix.ext
    intro j i
    change J i j = w j * A j i
    simp only [J, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change fderiv ℝ f p (Pi.single j 1) i = _
    rw [happly]
    fin_cases j <;> norm_num [Pi.single_apply, w, A, Fin.ext_iff]
  have hw : (∏ j, w j) = r * ρ := by
    simp [w, Fin.prod_univ_succ]
  change |J.det| = r * ρ * |A.det|
  rw [← Matrix.det_transpose J, hJ, Matrix.det_mul_column, hw, abs_mul,
    abs_of_pos (mul_pos hr hρ)]
