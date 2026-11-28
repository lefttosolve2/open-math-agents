import OMAStatements.S_oeis_a340615

-- Problem: A340615: a(n) = k/2 if k is even, otherwise (3k+1)/2, where k = n + floor((n+1)/5).
-- Upstream: formal-conjectures statements/oeis-a340615.lean:0 (declaration OMA.S_oeis_a340615.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! For m > 1 the floor term vanishes for n = 1 and n = 4 (2/(5m) < 1 and 5/(5m) < 1), so
k = n there and a_m(1) = (3*1+1)/2 = 2 = 4/2 = a_m(4): the sequence is not injective. -/

namespace A340615Aux

open OMA.S_oeis_a340615

theorem k1 (m : ℝ) (hm : 1 < m) : kk m 1 = 1 := by
  unfold kk
  have h : ⌊(((1 : ℕ) : ℝ) + 1) / (m * 5)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero, div_lt_one (by linarith : (0 : ℝ) < m * 5)]
    push_cast
    linarith
  rw [h]

theorem k4 (m : ℝ) (hm : 1 < m) : kk m 4 = 4 := by
  unfold kk
  have h : ⌊(((4 : ℕ) : ℝ) + 1) / (m * 5)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero, div_lt_one (by linarith : (0 : ℝ) < m * 5)]
    push_cast
    linarith
  rw [h]

end A340615Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a340615.main := by
  intro m hm hbij
  have h1 : OMA.S_oeis_a340615.f m 1 = 2 := by
    unfold OMA.S_oeis_a340615.f
    rw [A340615Aux.k1 m hm]
    decide
  have h4 : OMA.S_oeis_a340615.f m 4 = 2 := by
    unfold OMA.S_oeis_a340615.f
    rw [A340615Aux.k4 m hm]
    decide
  have := hbij.1 (h1.trans h4.symm)
  omega
