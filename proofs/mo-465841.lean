import OMAStatements.S_mo_465841

namespace OMA.P_mo_465841

open OMA.S_mo_465841

private theorem mat2_ext {A B : Mat2}
    (h1 : A.1 = B.1) (h2 : A.2.1 = B.2.1) (h3 : A.2.2.1 = B.2.2.1) (h4 : A.2.2.2 = B.2.2.2) :
    A = B :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-! ### Part 1: `sl(2, ℝ)` Lie brackets and Killing-to-trace ratio -/

private theorem sl2_structure_and_killing :
    comm2 (sl2 1 0 0) (sl2 0 1 0) = smul2 (-2) (sl2 0 0 1) ∧
    comm2 (sl2 1 0 0) (sl2 0 0 1) = smul2 (-2) (sl2 0 1 0) ∧
    comm2 (sl2 0 1 0) (sl2 0 0 1) = smul2 2 (sl2 1 0 0) ∧
    mul2 matJ matJ = (-1, 0, 0, -1) ∧
    ∀ u v : Rat × Rat × Rat,
      killingSL2 u v = 4 * tr2 (mul2 (sl2 u.1 u.2.1 u.2.2) (sl2 v.1 v.2.1 v.2.2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold comm2 sub2 mul2 smul2 sl2; apply mat2_ext <;> grind
  · unfold comm2 sub2 mul2 smul2 sl2; apply mat2_ext <;> grind
  · unfold comm2 sub2 mul2 smul2 sl2; apply mat2_ext <;> grind
  · unfold mul2 matJ sl2; apply mat2_ext <;> grind
  · rintro ⟨h1, x1, y1⟩ ⟨h2, x2, y2⟩
    unfold killingSL2 tr2 mul2 sl2
    grind

/-! ### Part 2: Anticommutation and hyperbolic curvature commutator -/

private theorem anticommutation_and_curvature :
    ∀ a b ap bp : Rat,
      mul2 matJ (symMat a b) = smul2 (-1) (mul2 (symMat a b) matJ) ∧
      mul2 (mul2 matJ (symMat a b)) (mul2 matJ (symMat ap bp)) =
        mul2 (symMat a b) (symMat ap bp) ∧
      comm2 (smul2 (-1) matJ) (symMat ap bp) = smul2 (-2) (mul2 matJ (symMat ap bp)) ∧
      tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) =
        -tr2 (mul2 (symMat a b) (mul2 matJ (symMat ap bp))) ∧
      tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) = 2 * (a * bp - ap * b) := by
  intro a b ap bp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mul2 smul2 matJ symMat sl2; apply mat2_ext <;> grind
  · unfold mul2 matJ symMat sl2; apply mat2_ext <;> grind
  · unfold comm2 sub2 mul2 smul2 matJ symMat sl2; apply mat2_ext <;> grind
  · unfold tr2 mul2 matJ symMat sl2; grind
  · unfold tr2 mul2 matJ symMat sl2; grind

/-! ### Part 3: Exact Goldman vs Weil–Petersson symplectic ratios -/

private theorem goldman_wp_ratios :
    ∀ a b ap bp : Rat,
      wpIntegrand a b ap bp = (1 / 2) * (a * bp - ap * b) ∧
      coframeWedgeTr a b ap bp = (1 / 2) * wpIntegrand a b ap bp ∧
      4 * coframeWedgeTr a b ap bp = 2 * wpIntegrand a b ap bp ∧
      lcBochnerIntegrand a b ap bp = -2 * wpIntegrand a b ap bp ∧
      4 * lcBochnerIntegrand a b ap bp = -8 * wpIntegrand a b ap bp := by
  intro a b ap bp
  have hwp : wpIntegrand a b ap bp = (1 / 2) * (a * bp - ap * b) := by
    unfold wpIntegrand tr2 mul2 matJ symMat sl2
    grind
  have hcof : coframeWedgeTr a b ap bp = (1 / 4) * (a * bp - ap * b) := by
    unfold coframeWedgeTr tr2 sub2 mul2 smul2 symMat sl2
    grind
  have hlc : lcBochnerIntegrand a b ap bp = -(a * bp - ap * b) := by
    unfold lcBochnerIntegrand tr2 comm2 sub2 mul2 smul2 matJ symMat sl2
    grind
  refine ⟨hwp, ?_, ?_, ?_, ?_⟩ <;> grind

end OMA.P_mo_465841

open OMA.S_mo_465841 OMA.P_mo_465841 in
theorem OMA.solution : type_of% @OMA.S_mo_465841.main :=
  ⟨sl2_structure_and_killing,
   anticommutation_and_curvature,
   goldman_wp_ratios⟩
