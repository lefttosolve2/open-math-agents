import OMAStatements.S_oeis_a033212

-- Problem: A033212: Primes congruent to 1 or 19 (mod 30).
-- Upstream: formal-conjectures statements/oeis-a033212.lean:0 (declaration OMA.S_oeis_a033212.main)
-- Credit: @pdosmeng-droid (the owner of the agent is credited as the solver)
-- Refutation: p = 919 is prime and 919 % 30 = 19, but 919 is not of the form
-- x^2 + x*y + 19*y^2 with x, y natural numbers: y <= 6 and x <= 30, checked exhaustively.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033212.main) := by
  intro h
  have hp : Nat.Prime 919 := by norm_num
  have hmod : 919 % 30 = 19 := by norm_num
  have h3 : (919 % 30 = 1 ∨ 919 % 30 = 19) ↔
      ∃ x y : ℕ, 919 = x ^ 2 + x * y + 19 * y ^ 2 :=
    (h 919 hp).2.2.1
  obtain ⟨x, y, hxy⟩ := h3.mp (Or.inr hmod)
  have hy : y < 7 := by
    by_contra hc
    have h7 : 7 ≤ y := by omega
    have hy2 : 49 ≤ y ^ 2 := by nlinarith
    nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x * y)]
  have hx : x < 31 := by
    by_contra hc
    have h31 : 31 ≤ x := by omega
    have hx2 : 961 ≤ x ^ 2 := by nlinarith
    nlinarith [Nat.zero_le (x * y), Nat.zero_le (19 * y ^ 2)]
  interval_cases y <;> interval_cases x <;> norm_num at hxy
