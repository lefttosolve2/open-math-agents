import OMAStatements.S_mo_122963

-- Reduction mo-122963.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_122963_R1

open OMA.S_mo_122963

def H1 : Prop := (∀ (n q : ℕ) (hn : 0<n), MeasurePreserving
      (fun Z : Fin q → E n => fun b => center hn (Z b))
      (Measure.pi fun _ : Fin q => stdGaussian (E n))
      (Measure.pi fun _ : Fin q => stdGaussian (H n)))

def H2 : Prop := (∀ (n p q : ℕ) (M : Fin p → Fin q → ℝ)
      (load : (Fin p → Fin p → ℝ) → Fin p → ℝ), Measurable load →
      ∀ (U : H n ≃ₗᵢ[ℝ] H n),
        (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
          (fun Z => ((joint M load Z).1, U (joint M load Z).2)) =
        (Measure.pi fun _ : Fin q => stdGaussian (H n)).map (joint M load))

def H3 : Prop := (∀ (n p : ℕ) (hn : 1<n) (X : Fin p → H n) (v : Fin p → ℝ)
      (lambda : ℝ), 0<lambda → ∀ i : Fin n,
      (∀ a, ∑ b, gram X a b * v b = lambda*v a) → (∑ a, (v a)^2)=1 →
      ‖normalized (score X v)‖ = 1 ∧
      Real.sqrt n * ((score X v : H n) : E n) i / Real.sqrt lambda =
        Real.sqrt ((n:ℝ)-1) * ⟪‖contrast (by omega) i‖⁻¹ • contrast (by omega) i,
                                  normalized (score X v)⟫)

def H4 : Prop := (∀ (n p q : ℕ), 1<n →
      ∀ (M : Fin p → Fin q → ℝ) (load : (Fin p → Fin p → ℝ) → Fin p → ℝ),
      Measurable load → ∀ (i : Fin n) (j : Fin (n-1)),
      (∀ᵐ Z ∂(Measure.pi fun _ : Fin q => stdGaussian (H n)),
        score (mix M Z) (load (gram (mix M Z))) ≠ 0) →
      (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
          (fun Z : Fin q → H n => Real.sqrt n * ((joint M load Z).2 : E n) i) =
        (product (n-1)).map (fun g => sphereScore g j)) ∧ (∀ (d : ℕ), 0<d → ∀ i : Fin d,
      (product d).map (fun g => g i) = normal ∧
      Real.sqrt (∫ g, (sphereScore g i-g i)^2 ∂(product d)) ≤ Real.sqrt (2/(d:ℝ)) ∧
      (∫ g, sphereScore g i ∂(product d)) = 0 ∧
      (∫ g, (sphereScore g i)^2 ∂(product d)) = 1 ∧
      (∫ g, (sphereScore g i)^4 ∂(product d)) = 3*d/(d+2)) ∧ (∀ (d : ℕ), 1<d → ∀ i : Fin d,
      (product d).map (fun g => (sphereScore g i)^2 / (d:ℝ)) =
        betaMeasure (1/2) (((d:ℝ)-1)/2)) ∧ (∀ (d : ℝ), 1<d →
      (∫ x, (d*x)*betaPDFReal (1/2) ((d-1)/2) x) = 1 ∧
      (∫ x, (d*x)^2*betaPDFReal (1/2) ((d-1)/2) x) = 3*d/(d+2)) ∧ (∀ (n : ℕ) (u : Fin n → ℝ) (M : ℝ), (∑ i, u i)=0 →
      (∑ i, (u i)^2) < n*M^2 →
      (∑ i : Fin n × Bool, columnA M i) = 0 ∧
      (∑ i, columnB u i) = 0 ∧ (∑ i, columnA M i * columnB u i) = 0 ∧
      (∑ i, (columnB u i)^2) < (∑ i : Fin n × Bool, (columnA M i)^2) ∧
      kurt (columnB u) = kurt u) ∧ (∀ k : ℕ, (∑ i, sparse k i) = 0 ∧ kurt (sparse k) = (k+2:ℝ)/2) ∧ kurt (fun b : Bool => if b then (1:ℝ) else -1) = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_122963.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_122963_R1
