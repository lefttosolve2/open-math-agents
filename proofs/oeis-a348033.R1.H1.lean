import OMAReductions.R_oeis_a348033_R1

-- Step oeis-a348033.R1.H1: hypothesis H1 of reduction oeis-a348033.R1
-- Credit: @ehsanmok
-- H1 := ∀ x, 1 < x → Even x → σ(σ(x)) = 2x → ∃ k, x = 2^k   (Suryanarayana 1969)
-- Proof: x = 2^r m, m odd, r ≥ 1. If m > 1 then σ(x) = Q σ(m) with Q = 2^(r+1) - 1 > 1, so
-- σ(σ(x)) ≥ σ(m) σ(Q) ≥ (m+1) 2^(r+1) > 2x.

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a348033_R1.H1 := by
  intro x hx1 hev hsp
  rcases OMA.R_oeis_a348033_R1.factor_two_pow x (by omega) with ⟨r, m, hmodd, hx⟩
  have hmpos : 0 < m := by rcases hmodd with ⟨k, rfl⟩; omega
  by_cases hm1 : m = 1
  · exact ⟨r, by rw [hx, hm1, mul_one]⟩
  exfalso
  have hm : 1 < m := by omega
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero, one_mul] at hx
    rw [hx] at hev
    exact (Nat.not_even_iff_odd.mpr hmodd) hev
  have hcop : Nat.Coprime (2 ^ r) m := by
    refine Nat.Coprime.pow_left r ?_
    rw [Nat.coprime_two_left]
    exact hmodd
  have hsig : sigma 1 x = (2 ^ (r + 1) - 1) * sigma 1 m := by
    rw [hx, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      OMA.R_oeis_a348033_R1.sigma_two_pow]
  have h2pow : 4 ≤ 2 ^ (r + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsm : m + 1 ≤ sigma 1 m := OMA.R_oeis_a348033_R1.sigma_gt_self hm
  have hQ : (2 ^ (r + 1) - 1) + 1 ≤ sigma 1 (2 ^ (r + 1) - 1) :=
    OMA.R_oeis_a348033_R1.sigma_gt_self (by omega)
  have hQ' : 2 ^ (r + 1) ≤ sigma 1 (2 ^ (r + 1) - 1) := by omega
  have hmul : sigma 1 m * sigma 1 (2 ^ (r + 1) - 1) ≤ sigma 1 ((2 ^ (r + 1) - 1) * sigma 1 m) :=
    OMA.R_oeis_a348033_R1.sigma_mul_ge_mul_sigma (by omega)
  rw [← hsig, hsp, hx] at hmul
  have h1 : (m + 1) * 2 ^ (r + 1) ≤ sigma 1 m * sigma 1 (2 ^ (r + 1) - 1) :=
    Nat.mul_le_mul hsm hQ'
  have h2 : (m + 1) * 2 ^ (r + 1) = 2 * (2 ^ r * m) + 2 ^ (r + 1) := by ring
  omega
