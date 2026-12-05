import OMAStatements.S_oeis_a226135

-- Reduction oeis-a226135.R1 of A226135: Let abcd... be the decimal expansion of n. Number of iterations of the map n -> f(n) needed to reach a number < 10, where f(n) = a
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a226135_R1

-- H1 is the worked example published in A226135: the trajectory of 62 under f,
-- 62 -> 36 -> 729 -> 58 -> 390625 -> 19715 -> 13 -> 1, seven iterations. Every equation is
-- decidable against the definition of f, so H1 is a faithfulness gate the kernel can check.
-- H2 is the analytic half of Giovanni Resta's 2013 argument: f n < n for every n above 10^10.
-- With d digits, f n is at most (d/2) * 9^9 + 9, which is below 10^(d-1) for d >= 11, so the
-- inequality holds; it makes every trajectory above 10^10 strictly decreasing.
-- H3 is the verified window: every n at most 10^10 reaches a number below 10. Resta reports this
-- checked by computer. The descent from H2 plus the window from H3 gives the conjecture.

def H1 : Prop :=
  OMA.S_oeis_a226135.f^[0] 62 = 62 /\
  OMA.S_oeis_a226135.f^[1] 62 = 36 /\
  OMA.S_oeis_a226135.f^[2] 62 = 729 /\
  OMA.S_oeis_a226135.f^[3] 62 = 58 /\
  OMA.S_oeis_a226135.f^[4] 62 = 390625 /\
  OMA.S_oeis_a226135.f^[5] 62 = 19715 /\
  OMA.S_oeis_a226135.f^[6] 62 = 13 /\
  OMA.S_oeis_a226135.f^[7] 62 = 1

def H2 : Prop :=
  ∀ n : ℕ, 10^10 < n → OMA.S_oeis_a226135.f n < n

def H3 : Prop :=
  ∀ n : ℕ, n ≤ 10^10 → ∃ k : ℕ, OMA.S_oeis_a226135.f^[k] n < 10

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a226135.main := by
  intro _ h2 h3
  refine fun n => Nat.strong_induction_on n (fun n ih => ?_)
  by_cases hb : n ≤ 10^10
  · exact h3 n hb
  · have hlt : OMA.S_oeis_a226135.f n < n := h2 n (Nat.not_le.mp hb)
    obtain ⟨k, hk⟩ := ih (OMA.S_oeis_a226135.f n) hlt
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_add_apply]
    exact hk

end OMA.R_oeis_a226135_R1
