import Mathlib

/-!
# Growth of the alternating twisted Mertens sum
Source: https://mathoverflow.net/questions/445289

For every primitive Dirichlet character of positive modulus the sum has a
logarithmic upper bound, and hence is little-o of every positive power of x.
In particular the proposed Ω bound fails for each 0 < ε < 1/2. The proof uses
the mean-zero periodic coefficient (-1)^j times the conjugate of χ(j+1)
and summation by parts. The page contains no posted answer.
-/

namespace OMA.S_mo_445289

noncomputable def twistedMertens {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, (ArithmeticFunction.moebius (j + 1) : ℂ) * χ (↑(j + 1))

noncomputable def alternatingSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range ⌊x⌋₊,
    (-1 : ℂ) ^ j * star (χ (↑(j + 1))) * twistedMertens χ (j + 1) / (↑(j + 1) : ℂ)

open Filter Asymptotics

theorem main :
    ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ →
        (alternatingSum χ) =o[atTop] (fun x : ℝ ↦ x ^ δ) := by
  sorry

end OMA.S_mo_445289
