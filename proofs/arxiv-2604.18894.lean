import OMAStatements.S_arxiv_2604_18894
import Mathlib

/-!
The inverse of the unitriangular matrix (1 x; 0 1) is (1 -x; 0 1), so both conjugated matrices and
the matrix A^t G A = (2, 2x+1; 2x+1, 2x^2+2x+2) are computed by explicit two by two products.
Feasibility then reads -2x-1 >= 0 and 1+x >= 0 (the other entries are nonnegative on that
interval), the objective is 4+2x+2x^2, and the optimization claims are elementary inequalities
for this quadratic on [-1, -1/2]. The matrix A^t G A is diagonal exactly when 2x+1 = 0.
-/

private lemma arxiv_2604_18894_m22 (a b c d a' b' c' d' : ℝ) (h1 : a = a') (h2 : b = b')
    (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) = !![a', b'; c', d'] := by
  rw [h1, h2, h3, h4]

private lemma arxiv_2604_18894_nonneg (a b c d : ℝ) :
    (∀ i j, 0 ≤ (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) i j) ↔
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) := by
  constructor
  · intro h
    exact ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩
  · rintro ⟨ha, hb, hc, hd⟩ i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hd

open OMA.S_arxiv_2604_18894 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18894.main := by
  have hA : ∀ x : ℝ, A x = !![1, x; 0, 1] := fun _ => rfl
  have hAs1 : As1 = !![0, -1; 0, 2] := rfl
  have hAs2 : As2 = !![1, 1; 1, 1] := rfl
  have hG : G = !![2, 1; 1, 2] := rfl
  have hinv : ∀ x : ℝ, (A x)⁻¹ = !![1, -x; 0, 1] := by
    intro x
    apply Matrix.inv_eq_right_inv
    rw [hA x, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact arxiv_2604_18894_m22 _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
  have h1 : ∀ x : ℝ, (A x)⁻¹ * As1 * A x = !![0, -2 * x - 1; 0, 2] := by
    intro x
    rw [hinv x, hA x, hAs1, Matrix.mul_fin_two, Matrix.mul_fin_two]
    exact arxiv_2604_18894_m22 _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
  have h2 : ∀ x : ℝ, (A x)⁻¹ * As2 * A x = !![1 - x, 1 - x ^ 2; 1, 1 + x] := by
    intro x
    rw [hinv x, hA x, hAs2, Matrix.mul_fin_two, Matrix.mul_fin_two]
    exact arxiv_2604_18894_m22 _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
  have hT : ∀ x : ℝ, (A x).transpose = !![1, 0; x, 1] := fun x =>
    (Matrix.eta_fin_two _).trans (arxiv_2604_18894_m22 _ _ _ _ _ _ _ _ rfl rfl rfl rfl)
  have hP : ∀ x : ℝ, (A x).transpose * G * A x =
      !![2, 2 * x + 1; 2 * x + 1, 2 * x ^ 2 + 2 * x + 2] := by
    intro x
    rw [hT x, hA x, hG, Matrix.mul_fin_two, Matrix.mul_fin_two]
    exact arxiv_2604_18894_m22 _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)
  have hfeas : ∀ x : ℝ, Feasible x ↔ (-1 ≤ x ∧ x ≤ -1 / 2) := by
    intro x
    unfold Feasible
    rw [h1 x, h2 x, arxiv_2604_18894_nonneg, arxiv_2604_18894_nonneg]
    constructor
    · rintro ⟨⟨_, h, _, _⟩, ⟨_, _, _, h'⟩⟩
      constructor <;> linarith
    · rintro ⟨ha, hb⟩
      refine ⟨⟨le_refl _, by linarith, le_refl _, by norm_num⟩,
        ⟨by linarith, ?_, by norm_num, by linarith⟩⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) (by linarith : (0 : ℝ) ≤ 1 - x)]
  have hf : ∀ x : ℝ, f x = 4 + 2 * x + 2 * x ^ 2 := by
    intro x
    unfold f
    rw [hP x, Matrix.trace_fin_two]
    show (2 : ℝ) + (2 * x ^ 2 + 2 * x + 2) = 4 + 2 * x + 2 * x ^ 2
    ring
  have hfm1 : f (-1) = 4 := by
    rw [hf]
    norm_num
  have hfh : f (-1 / 2) = 7 / 2 := by
    rw [hf]
    norm_num
  refine ⟨fun x => ⟨h1 x, h2 x⟩, fun x => (hfeas x).trans Set.mem_Icc.symm, hf,
    ⟨(hfeas (-1)).mpr ⟨le_refl _, by norm_num⟩, ?_⟩,
    ⟨(hfeas (-1 / 2)).mpr ⟨by norm_num, le_refl _⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨ha, hb⟩ := (hfeas x).mp hx
    rw [hfm1, hf x]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x + 1) (by linarith : (0 : ℝ) ≤ -x)]
    · intro h
      have h0 : x * (x + 1) = 0 := by linear_combination (1 / 2 : ℝ) * h
      rcases mul_eq_zero.mp h0 with h3 | h3
      · exfalso
        linarith
      · linarith
  · intro x _
    rw [hfh, hf x]
    constructor
    · nlinarith [sq_nonneg (x + 1 / 2)]
    · intro h
      have h0 : (x + 1 / 2) ^ 2 = 0 := by linear_combination (1 / 2 : ℝ) * h
      have h3 : x + 1 / 2 = 0 := (pow_eq_zero_iff (two_ne_zero)).mp h0
      linarith
  · exact (h1 (-1)).trans
      (arxiv_2604_18894_m22 _ _ _ _ _ _ _ _ rfl (by norm_num) rfl rfl)
  · exact (h2 (-1)).trans
      (arxiv_2604_18894_m22 _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) rfl (by norm_num))
  · intro x
    rw [hP x]
    constructor
    · intro h
      have h01 : 2 * x + 1 = 0 := h (by decide : (0 : Fin 2) ≠ 1)
      linarith
    · intro hx i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · show 2 * x + 1 = 0
        linarith
      · show 2 * x + 1 = 0
        linarith
      · exact absurd rfl hij
