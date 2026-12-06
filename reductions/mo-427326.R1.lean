import OMAStatements.S_mo_427326

-- Reduction mo-427326.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_427326_R1

open OMA.S_mo_427326

def H1 : Prop := -- 1. Question 1 (obstruction): literal Eq. (2) with e^{iπ a} - e^{-iπ a} cannot hold over ℚ
    -- whenever p ∈ ℤ[z^2] has p(0) = 1 and [z^2] p ≠ 0.
    (∀ p : Polynomial ℤ, IsConwayPoly p → p.coeff 2 ≠ 0 →
      PowerSeries.coeff 2 (invConway p (Complex.I * (Real.pi : ℂ))) =
        ((4 * (p.coeff 2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) ∧
      ¬ ∃ D : ℕ → ℚ,
        PowerSeries.mk (fun n => if n % 2 = 0 then (D (n / 2) : ℂ) else 0) =
          invConway p (Complex.I * (Real.pi : ℂ)))

def H2 : Prop := -- 2. Question 1 (rescaling resolution & explicit ∇(z) = 1 + z^2 expansion):
    -- replacing iπ a by u/2 (u = 2π i a) yields a rational even series, matching 1 + 4π^2 a^2 +
    -- (44/3)π^4 a^4 + (2408/45)π^6 a^6 + O(a^7) for ∇(z) = 1 + z^2.
    ((∀ p : Polynomial ℤ, IsConwayPoly p →
      (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) (invConway p (1 / 2 : ℚ)) = 0) ∧
      (∀ n : ℕ, PowerSeries.coeff n (invConway p (Complex.I * (Real.pi : ℂ))) =
        ((PowerSeries.coeff n (invConway p (1 / 2 : ℚ)) : ℚ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I) ^ n)) ∧
     let p₀ : Polynomial ℤ := 1 + Polynomial.X ^ 2
     PowerSeries.coeff 0 (invConway p₀ (1 / 2 : ℚ)) = 1 ∧
     PowerSeries.coeff 2 (invConway p₀ (1 / 2 : ℚ)) = -1 ∧
     PowerSeries.coeff 4 (invConway p₀ (1 / 2 : ℚ)) = 11 / 12 ∧
     PowerSeries.coeff 6 (invConway p₀ (1 / 2 : ℚ)) = -301 / 360)

def H3 : Prop := -- 3. Question 2 (Eq. (1) ↔ Eq. (3) degree bound, exact inverse u(z) = 2 arsinh(z/2), and
    -- identification of V^{(0)}(z) = (diagSeriesH D)(u(z)) ≠ diagSeriesH D).
    ((∀ D : ℕ → ℕ → ℚ, seriesV1 D = seriesV3 D ↔ ∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) ∧
     ((twoSinh (1 / 2 : ℚ)).subst twoArsinhHalf = PowerSeries.X ∧
      twoArsinhHalf.subst (twoSinh (1 / 2 : ℚ)) = PowerSeries.X ∧
      ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf) ^ 2 -
        PowerSeries.X * ((expScaled (1 / 2 : ℚ)).subst twoArsinhHalf) - 1 = 0) ∧
     (∀ D : ℕ → ℕ → ℚ,
      PowerSeries.constantCoeff (reshuffledV D) = (diagSeriesH D).subst twoArsinhHalf))

def H4 : Prop := -- 4. Question 2 (exact equivalence V^{(0)}(z) = 1 / ∇(z) ↔ corrected Eq. (2)):
    (∀ (D : ℕ → ℕ → ℚ) (p : Polynomial ℤ), IsConwayPoly p →
      (PowerSeries.constantCoeff (reshuffledV D) =
          (evalPolySeries p (PowerSeries.X : PowerSeries ℚ))⁻¹ ↔
        diagSeriesH D = invConway p (1 / 2 : ℚ))) ∧ -- 5. Question 3 (equivalence of Eq. (1)+(2) in h = q - 1 and Eq. (6) in q = e^ħ):
    (∀ D : ℕ → ℕ → ℚ,
      ((∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) ↔ (∀ i j : ℕ, j < i → aCoeff D i j = 0)) ∧
      ((∀ m n : ℕ, m ≤ n → n < 2 * m → D m n = 0) →
        diagSeriesHbar D = diagSeriesH D ∧
        ∀ p : Polynomial ℤ, IsConwayPoly p →
          (diagSeriesHbar D = invConway p (1 / 2 : ℚ) ↔
            diagSeriesH D = invConway p (1 / 2 : ℚ))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_427326.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_427326_R1
