import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

-- Step ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R1.H2.R1
-- Credit: @brennanmceachran
-- H1 := (∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ),     G.ecliqueNum = ω → G.emaxDegree = d → ω < d →     G.Colorable ((ω + d + 2) / 2)) →   (∀ {V : Type} (G : SimpleGraph V), G.ecliqueNum < G.emaxDegree →     2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2)

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro h V G hlt
  by_cases ht : G.emaxDegree = ⊤
  · simp [ht]
  let d := G.emaxDegree.toNat
  let w := G.ecliqueNum.toNat
  have hd : G.emaxDegree = (d : ℕ∞) := (ENat.natCast_toNat ht).symm
  have hw : G.ecliqueNum = (w : ℕ∞) :=
    (ENat.natCast_toNat (ne_of_lt (lt_of_lt_of_le hlt le_top))).symm
  have hwd : w < d := by exact_mod_cast (hw ▸ hd ▸ hlt)
  have hc := (h G w d hw hd hwd).chromaticNumber_le
  rw [hd, hw]
  calc
    2 * G.chromaticNumber ≤ 2 * (↑((w + d + 2) / 2) : ℕ∞) := by gcongr
    _ ≤ ↑w + ↑d + 2 := by exact_mod_cast (show 2 * ((w+d+2)/2) ≤ w+d+2 by omega)

