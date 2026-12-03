import OMAStatements.S_mo_429481

/-!
Independent polynomial-inverse verification of the supplied tangent frame.
Statement/frame: @marcusbuffett, merged commit f03c9038c2. Original question:
Mariano Suárez-Álvarez, MO429481; related constructions: MO500443.
-/

open Matrix

namespace D8TangentFrame

noncomputable def frame (x : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 4) ℝ :=
  let a := x 0
  let b := x 1
  let c := x 2
  !![1-a*a, a*b, 0, -c;
    -a*b, b*b-1, c, 0;
    -a*c, b*c, -b, a;
    -a*b, 1-a*a, c, 0;
    1-b*b, -a*b, 0, c;
    -b*c, -a*c, -a, -b]

def tangentPair (x : Fin 3 → ℝ) (w : Fin 6 → ℝ) : Prop :=
  x 0 * w 0 + x 1 * w 1 + x 2 * w 2 = 0 ∧
    x 0 * w 3 + x 1 * w 4 + x 2 * w 5 = 0

noncomputable def proj (x : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let a := x 0
  let b := x 1
  let c := x 2
  !![1-a*a, -a*b, -a*c, 0, 0, 0;
    -a*b, 1-b*b, -b*c, 0, 0, 0;
    -a*c, -b*c, 1-c*c, 0, 0, 0;
    0, 0, 0, 1-a*a, -a*b, -a*c;
    0, 0, 0, -a*b, 1-b*b, -b*c;
    0, 0, 0, -a*c, -b*c, 1-c*c]

lemma gram (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    (frame x).transpose * frame x = (1 + x 2 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals first
    | (solve | ring)
    | (solve | linear_combination hx)
    | (solve | linear_combination (x 0 ^ 2 + x 1 ^ 2 - 1) * hx)

lemma frame_proj (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    frame x * (frame x).transpose = (1 + x 2 ^ 2) • proj x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame, proj, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals first
    | (solve | ring)
    | (solve | linear_combination hx)
    | (solve | linear_combination -hx)
    | (solve | linear_combination (x 0 ^ 2) * hx)
    | (solve | linear_combination (x 1 ^ 2) * hx)
    | (solve | linear_combination (1 + x 2 ^ 2) * hx)
    | (solve | linear_combination (x 0 * x 1) * hx)
    | (solve | linear_combination (x 0 * x 2) * hx)
    | (solve | linear_combination (x 1 * x 2) * hx)

lemma proj_fixed (x : Fin 3 → ℝ) (w : Fin 6 → ℝ) (hw : tangentPair x w) :
    proj x *ᵥ w = w := by
  ext i
  fin_cases i <;> simp [proj, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · linear_combination -(x 0) * hw.1
  · linear_combination -(x 1) * hw.1
  · linear_combination -(x 2) * hw.1
  · linear_combination -(x 0) * hw.2
  · linear_combination -(x 1) * hw.2
  · linear_combination -(x 2) * hw.2

lemma tangent_frame (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1)
    (v : Fin 4 → ℝ) : tangentPair x (frame x *ᵥ v) := by
  constructor <;> simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · linear_combination (-(x 0) * v 0 + x 1 * v 1) * hx
  · linear_combination (-(x 1) * v 0 - x 0 * v 1) * hx

lemma coordinates (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1)
    (w : Fin 6 → ℝ) (hw : tangentPair x w) :
    ∃! v, frame x *ᵥ v = w := by
  let r : ℝ := 1 + x 2 ^ 2
  have hr : r ≠ 0 := by change 1 + x 2 ^ 2 ≠ 0; positivity
  let L : Matrix (Fin 4) (Fin 6) ℝ := r⁻¹ • (frame x).transpose
  have hLF : L * frame x = 1 := by
    change (r⁻¹ • (frame x).transpose) * frame x = 1
    rw [Matrix.smul_mul, gram x hx]
    change r⁻¹ • (r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hFL : frame x * L = proj x := by
    change frame x * (r⁻¹ • (frame x).transpose) = proj x
    rw [Matrix.mul_smul, frame_proj x hx]
    change r⁻¹ • (r • proj x) = proj x
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  refine ⟨L *ᵥ w, ?_, ?_⟩
  · change frame x *ᵥ (L *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, hFL, proj_fixed x w hw]
  · intro v hv
    have h := congrArg (fun y => L *ᵥ y) hv
    rw [Matrix.mulVec_mulVec, hLF, Matrix.one_mulVec] at h
    exact h

theorem whole :
    (∀ i j, ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => frame x i j)) ∧
    ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      (∀ v, tangentPair x (frame x *ᵥ v)) ∧
      (∀ w, tangentPair x w → ∃! v, frame x *ᵥ v = w) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop
  · intro x hx
    exact ⟨tangent_frame x hx, fun w hw => coordinates x hx w hw⟩

end D8TangentFrame

theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  simpa only [OMA.S_mo_429481.frame, OMA.S_mo_429481.tangentPair,
    D8TangentFrame.frame, D8TangentFrame.tangentPair] using D8TangentFrame.whole
