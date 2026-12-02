import OMAStatements.S_arxiv_2404_13717
import Mathlib

open OMA.S_arxiv_2404_13717

/-! Proof: (P1) and (P3) are coordinate computations. For (P2), `DH(x)(v)` is the derivative at
`0` of the cubic polynomial `t ↦ H(x + t v)`, whose linear coefficient vanishes for `v = F x`. -/

private theorem Hline (η : ℝ) (x v : Fin 4 → ℝ) : (fun t : ℝ => H η (x + t • v)) = fun t =>
    H η x + (x 0 * v 0 - x 0 ^ 2 * v 0 - η * x 1 * v 1 + v 1 * x 3 + x 1 * v 3 - x 2 * v 2) * t
    + (1 / 2 * v 0 ^ 2 - x 0 * v 0 ^ 2 - η / 2 * v 1 ^ 2 + v 1 * v 3 - 1 / 2 * v 2 ^ 2) * t ^ 2
    + (-(1 / 3) * v 0 ^ 3) * t ^ 3 := by
  funext t; simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem dcubic (a b c d : ℝ) :
    deriv (fun t : ℝ => a + b * t + c * t ^ 2 + d * t ^ 3) 0 = b := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul d)
  rw [show (fun t : ℝ => a + b * t + c * t ^ 2 + d * t ^ 3) =
    (((fun x => a + b * id x) + fun y => c * y ^ 2) + fun y => d * y ^ 3) from rfl, h.deriv]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_13717.main := by
  intro η
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [R]
  · funext i; fin_cases i <;> simp [R, F]
  · have hd : DifferentiableAt ℝ (H η) x := by unfold H; fun_prop
    rw [← hd.lineDeriv_eq_fderiv, lineDeriv, Hline, dcubic]
    simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    simp
    ring
  · constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp [F] at h0 h1 h2 h3
      have : x 0 * (x 0 - 1) = 0 := by rw [h1] at h3; linear_combination h3
      rcases mul_eq_zero.1 this with h | h
      · left; funext i; fin_cases i <;> simp [h, h0, h1, h2]
      · right; funext i; fin_cases i <;> simp [h0, h1, h2]; linarith
    · rintro (rfl | rfl) <;> funext i <;> fin_cases i <;> simp [F]
  · simp [H]
  · simp [H]; norm_num
  · simp [H]; norm_num
