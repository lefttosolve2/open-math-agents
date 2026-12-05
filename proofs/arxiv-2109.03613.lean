import OMAStatements.S_arxiv_2109_03613
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A hA a b u z ha hb hta htb
  let v : OMA.S_arxiv_2109_03613.Spacetime := (1, u z)
  let q : ℝ := OMA.S_arxiv_2109_03613.spatialDiv u z
  have hda : fderiv ℝ a z v = -(1 + a z) * q := by
    dsimp [q, OMA.S_arxiv_2109_03613.materialDeriv] at hta ⊢
    linarith
  have hdb : fderiv ℝ b z v = -(1 + b z) * q := by
    dsimp [q, OMA.S_arxiv_2109_03613.materialDeriv] at htb ⊢
    linarith
  have hf : OMA.S_arxiv_2109_03613.effectivePressure A a b =
      (fun x => A * (a x + 1)^2 + (1/2:ℝ) * (b x + 1)^2 - 3/2) := by
    funext x
    rfl
  have hp : HasFDerivAt (OMA.S_arxiv_2109_03613.effectivePressure A a b)
      (A • (2 • (a z + 1) ^ (2 - 1)) • fderiv ℝ a z +
        (1 / 2 : ℝ) • (2 • (b z + 1) ^ (2 - 1)) • fderiv ℝ b z) z := by
    rw [hf]
    have h1 := (((ha.hasFDerivAt.add_const 1).pow 2).const_smul A)
    have h2 := (((hb.hasFDerivAt.add_const 1).pow 2).const_smul (1 / 2 : ℝ))
    have h := (h1.add h2).add_const (-3 / 2 : ℝ)
    simpa [smul_eq_mul] using h
  have hc : HasFDerivAt
      (OMA.S_arxiv_2109_03613.effectivePressure A a b - (3 : ℝ) • a)
      (A • (2 • (a z + 1) ^ (2 - 1)) • fderiv ℝ a z +
        (1 / 2 : ℝ) • (2 • (b z + 1) ^ (2 - 1)) • fderiv ℝ b z -
        (3 : ℝ) • fderiv ℝ a z) z := by
    exact hp.sub (ha.hasFDerivAt.const_smul (3 : ℝ))
  have hdd := hc.fderiv
  dsimp [OMA.S_arxiv_2109_03613.materialDeriv,
    OMA.S_arxiv_2109_03613.densityCorrection]
  rw [show OMA.S_arxiv_2109_03613.densityCorrection A a b = OMA.S_arxiv_2109_03613.effectivePressure A a b - (3 : ℝ) • a by rfl, hdd]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hda, hdb]
  simp [OMA.S_arxiv_2109_03613.effectivePressure, q]
  ring
