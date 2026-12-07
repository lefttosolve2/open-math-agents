import Mathlib

/-!
# A biquadratic field monogenic over Q(sqrt n) with n and m not coprime

Source: https://mathoverflow.net/questions/474481
Credit: @t1c1

The question studies K = Q(sqrt n, sqrt m) for square-free integers n, m and remarks that K seems
to be monogenic over Q(sqrt n) in around 1/3 of cases and only if m, n are coprime. `main` states
the only-if part: for square-free n, m with n, m, 1 distinct, if the ring of integers of K equals
O[theta] for some theta in it, where O is the ring of integers of Q(sqrt n), then n and m are
coprime. K is any number field generated over Q by a and b with a^2 = n and b^2 = m, and O is the
set of algebraic integers of K that lie in Q(a).
-/

namespace OMA.S_mo_474481

open NumberField

theorem main : ∀ (n m : ℤ), Squarefree n → Squarefree m → n ≠ 1 → m ≠ 1 → n ≠ m →
    ∀ (K : Type) [Field K] [NumberField K] (a b : K), a ^ 2 = n → b ^ 2 = m →
    IntermediateField.adjoin ℚ {a, b} = ⊤ →
    (∃ θ : 𝓞 K, ∀ x : 𝓞 K, ∃ p : Polynomial (𝓞 K),
      (∀ i, (p.coeff i : K) ∈ IntermediateField.adjoin ℚ {a}) ∧ p.eval θ = x) →
    IsCoprime n m := by
  sorry

end OMA.S_mo_474481
