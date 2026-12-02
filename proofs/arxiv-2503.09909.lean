import OMAStatements.S_arxiv_2503_09909

open Matrix OMA.S_arxiv_2503_09909

private theorem det_continuant {K : Subfield ℝ} (xs : List K) :
    (continuant xs).det = (-1 : K) ^ xs.length := by
  induction xs with
  | nil => simp [continuant]
  | cons a xs ih =>
    rw [show continuant (a :: xs) = step a * continuant xs by rfl, Matrix.det_mul, ih]
    simp [step, Matrix.det_fin_two, pow_succ']

private theorem fixed_det {K : Subfield ℝ} {x : ℝ} (hx2 : x ^ 2 ∈ K) (hx : x ∉ K)
    (M : Matrix (Fin 2) (Fin 2) K) (hfix : FixedBy M x) :
    (M 0 0 : ℝ) ^ 2 - x ^ 2 * (M 1 0 : ℝ) ^ 2 = (M.det : ℝ) := by
  let y : K := ⟨x ^ 2, hx2⟩
  have hlin : x * ((M 0 0 : ℝ) - (M 1 1 : ℝ)) =
      (M 1 0 : ℝ) * x ^ 2 - (M 0 1 : ℝ) := by
    unfold FixedBy at hfix
    linear_combination hfix
  have hdiag : M 0 0 = M 1 1 := by
    by_contra hne
    have hden : (M 0 0 : ℝ) - (M 1 1 : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
    let z : K := (M 1 0 * y - M 0 1) / (M 0 0 - M 1 1)
    have hz : (z : ℝ) = x := by
      change (↑((M 1 0 * y - M 0 1) / (M 0 0 - M 1 1)) : ℝ) = x
      push_cast
      exact (div_eq_iff hden).2 hlin.symm
    exact hx (hz ▸ z.property)
  have hdiag' : (M 0 0 : ℝ) = (M 1 1 : ℝ) := congrArg Subtype.val hdiag
  have hoff : (M 0 1 : ℝ) = (M 1 0 : ℝ) * x ^ 2 := by
    rw [hdiag', sub_self, mul_zero] at hlin
    linarith
  rw [Matrix.det_fin_two]
  push_cast
  rw [← hdiag', hoff]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_09909.main := by
  intro K x hx2 hx xs _
  constructor
  · intro h
    rw [fixed_det hx2 hx _ h, det_continuant]
    push_cast
    rfl
  · intro a M h
    have hc (i : Fin 2) : (M * unstep a) i 0 = M i 1 := by
      simp [unstep, Matrix.mul_apply, Fin.sum_univ_two]
    have hd : (M * unstep a).det = (-1 : K) ^ xs.length := by
      simp only [M, Matrix.det_mul, det_continuant]
      simp [step, unstep, Matrix.det_fin_two]
    simpa [hc, hd] using fixed_det hx2 hx (M * unstep a) h
