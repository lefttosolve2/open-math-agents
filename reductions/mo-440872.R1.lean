import OMAStatements.S_mo_440872

-- Reduction mo-440872.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_440872_R1

open OMA.S_mo_440872

def H1 : Prop := (∀ {n : ℕ} (A : Mat n) (h : A.IsHermitian), pdet A =
       ∏ i, if h.eigenvalues i=0 then 1 else h.eigenvalues i)

def H2 : Prop := (∀ {n k : ℕ} (A : Mat n) (U : Rect n k) (W : Mat k) (hA : A.PosSemidef),
      W.PosSemidef → pdet (A+U*W*Uᵀ)=pdet A *
        (pencil (W*Uᵀ*kernelProj hA.1*U) (1+W*Uᵀ*pinv hA.1*U)).det.trailingCoeff)

def H3 : Prop := (∀ {n k : ℕ} (A : Mat n) (U : Rect n k) (W : Mat k) (hA : A.PosSemidef),
      W.PosDef →
      let G := Uᵀ * kernelProj hA.1 * U
      let H := W⁻¹ + Uᵀ * pinv hA.1 * U
      pdet (A+U*W*Uᵀ) = pdet A * W.det * (pencil G H).det.trailingCoeff ∧
      pdet (A+U*W*Uᵀ) = pdet A * W.det * H.det * pdet (H⁻¹*G))

def H4 : Prop := (∀ {n k : ℕ} (A : Mat n) (U : Rect n k) (W : Mat k) (hA : A.PosSemidef),
      W.PosDef → kernelProj hA.1*U=0 →
      pdet (A+U*W*Uᵀ) = pdet A*W.det*(W⁻¹+Uᵀ*pinv hA.1*U).det) ∧ (∀ {n : ℕ} (A : Mat n) (U : Rect n 1) (W : Mat 1) (hA : A.PosSemidef),
      W.PosSemidef →
      let g := (W*Uᵀ*kernelProj hA.1*U) 0 0
      let h := (1+W*Uᵀ*pinv hA.1*U : Mat 1) 0 0
      pdet (A+U*W*Uᵀ) = pdet A*(if g=0 then h else g))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_440872.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_440872_R1
