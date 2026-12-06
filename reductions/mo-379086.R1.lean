import OMAStatements.S_mo_379086

-- Reduction mo-379086.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_379086_R1

open OMA.S_mo_379086

def H1 : Prop := (∀ n k : ℕ, 1≤k → k≤n →
      (finitePositive n k ↔ k=n) ∧
      ((law n).real (terminates k 1) = DieExtinction.q n k) ∧
      ((law n).real (terminates k 1) = 1 ↔ n-1 ≤ k) ∧
      (∀ N : ℕ, 0 < (∫ ω, pay k (gain k) (N+1) 1 ω ∂law n) ↔ threshold n ≤ k) ∧
      (k<n → (∫⁻ ω, lifetime k 1 ω ∂law n)=⊤) ∧
      (k<n → ∀ sgn : ℝ, 0 < sgn*drift n k →
        (∫⁻ ω, terminalPart (n:=n) k (-sgn) 0 ω ∂law n)<⊤ ∧
        (∫⁻ ω, terminalPart (n:=n) k sgn ⊤ ω ∂law n)=⊤) ∧
      (drift n k=0 → ∀ᵐ ω ∂law n,
        let S := fun N => (DieDriftLaw.partialSum (score k) N ω : EReal)
        limsup S atTop = ⊤ ∧ liminf S atTop = ⊥ ∧ ¬∃ y : EReal, Tendsto S atTop (𝓝 y)))

def H2 : Prop := (∀ n : ℕ, 0<n → 1≤threshold n ∧ threshold n≤n ∧
      ∀ N : ℕ, (∫ ω, pay n (gain n) (N+1) 1 ω ∂law n)=((n:ℝ)+1)/2)

def H3 : Prop := (∀ z : ℤ, (law 3).real {ω | cash (n:=3) 2 ω=(z:ℝ)} =
      6*Real.sqrt 3/(Real.pi*(9*(2*(z:ℝ)-3)^2-1)))

def H4 : Prop := ((∫⁻ ω, ENNReal.ofReal (cash (n:=3) 2 ω) ∂law 3)=⊤ ∧
      (∫⁻ ω, ENNReal.ofReal (-(cash (n:=3) 2 ω)) ∂law 3)=⊤)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_379086.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_379086_R1
