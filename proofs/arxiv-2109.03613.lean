import OMAStatements.S_arxiv_2109_03613
import Mathlib

/-!
The correction `δ = A (a + 1) ^ 2 + (b + 1) ^ 2 / 2 - 3 / 2 - 3 a` has derivative
`(2 A (a + 1) - 3) da + (b + 1) db`. Evaluating at the direction `(1, u)` and inserting the two
continuity equations `D a = -(1 + a) div u` and `D b = -(1 + b) div u` gives the identity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A _ a b u z ha hb h1 h2
  have ha1 : HasFDerivAt (fun y => a y + 1) (fderiv ℝ a z) z := ha.hasFDerivAt.add_const 1
  have hb1 : HasFDerivAt (fun y => b y + 1) (fderiv ℝ b z) z := hb.hasFDerivAt.add_const 1
  have hd : HasFDerivAt
      (fun y => A * ((a y + 1) * (a y + 1)) + (1 / 2 : ℝ) * ((b y + 1) * (b y + 1)) - 3 / 2
        - 3 * a y)
      (A • ((a z + 1) • fderiv ℝ a z + (a z + 1) • fderiv ℝ a z)
        + (1 / 2 : ℝ) • ((b z + 1) • fderiv ℝ b z + (b z + 1) • fderiv ℝ b z)
        - (3 : ℝ) • fderiv ℝ a z) z :=
    ((((ha1.mul ha1).const_mul A).add ((hb1.mul hb1).const_mul (1 / 2 : ℝ))).sub_const
      (3 / 2 : ℝ)).sub (ha.hasFDerivAt.const_mul 3)
  have hfun : OMA.S_arxiv_2109_03613.densityCorrection A a b = fun y =>
      A * ((a y + 1) * (a y + 1)) + (1 / 2 : ℝ) * ((b y + 1) * (b y + 1)) - 3 / 2 - 3 * a y := by
    funext y
    unfold OMA.S_arxiv_2109_03613.densityCorrection OMA.S_arxiv_2109_03613.effectivePressure
    ring
  have hd' : HasFDerivAt (OMA.S_arxiv_2109_03613.densityCorrection A a b)
      (A • ((a z + 1) • fderiv ℝ a z + (a z + 1) • fderiv ℝ a z)
        + (1 / 2 : ℝ) • ((b z + 1) • fderiv ℝ b z + (b z + 1) • fderiv ℝ b z)
        - (3 : ℝ) • fderiv ℝ a z) z := by
    rw [hfun]
    exact hd
  unfold OMA.S_arxiv_2109_03613.materialDeriv at h1 h2 ⊢
  rw [hd'.fderiv]
  show A * ((a z + 1) * fderiv ℝ a z (1, u z) + (a z + 1) * fderiv ℝ a z (1, u z))
      + 1 / 2 * ((b z + 1) * fderiv ℝ b z (1, u z) + (b z + 1) * fderiv ℝ b z (1, u z))
      - 3 * fderiv ℝ a z (1, u z)
      + OMA.S_arxiv_2109_03613.densityCorrection A a b z * OMA.S_arxiv_2109_03613.spatialDiv u z
      + OMA.S_arxiv_2109_03613.effectivePressure A a b z * OMA.S_arxiv_2109_03613.spatialDiv u z
      = 0
  unfold OMA.S_arxiv_2109_03613.densityCorrection OMA.S_arxiv_2109_03613.effectivePressure
  linear_combination (2 * A * (a z + 1) - 3) * h1 + (b z + 1) * h2
