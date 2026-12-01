import OMAStatements.S_arxiv_2606_09096

open OMA.S_arxiv_2606_09096

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let w : ℂ := z + (Real.pi : ℂ) * n / a
  have hphase : (a : ℂ) * w = (a : ℂ) * z + n * (Real.pi : ℂ) := by
    dsimp [w]
    field_simp
    <;> ring
  have hintegrand (x : ℝ) :
      intervalMode a n x * Complex.exp (Complex.I * z * x) =
        Complex.exp ((Complex.I * w) * x) := by
    unfold intervalMode
    rw [← Complex.exp_add]
    congr 1
    dsimp [w]
    ring
  simp only [hintegrand, ← hphase]
  change (∫ x in -a..a, Complex.exp ((Complex.I * w) * x)) =
    if w = 0 then 2 * (a : ℂ) else 2 * Complex.sin ((a : ℂ) * w) / w
  by_cases hw : w = 0
  · rw [if_pos hw, hw]
    simp
    <;> ring
  · rw [if_neg hw, integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero hw)]
    push_cast
    rw [show Complex.I * w * (a : ℂ) = ((a : ℂ) * w) * Complex.I by ring,
      show Complex.I * w * -(a : ℂ) = -((a : ℂ) * w) * Complex.I by ring]
    rw [div_mul_eq_div_div, div_eq_mul_inv _ Complex.I, Complex.inv_I, Complex.sin, neg_mul]
    congr 1
    ring
