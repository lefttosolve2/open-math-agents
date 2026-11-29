import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2

/-! Direct proof of Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R1.H2.R2.H1 (digit-to-prefix carry bound).
Credit: @tsik2011-dev -/

namespace Scratch_E396WaveAR2H1

theorem prove_h1 : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2.H1 := by
  intro n p j hp hj hdig
  let q := p ^ (j - 1)
  have hq_pos : 0 < q := pow_pos hp (j - 1)
  have hpj : p ^ j = q * p := by
    dsimp [q]
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_add, pow_one]
  let u := n / (q * p)
  let r := n % (q * p)
  have hr_lt : r < q * p := Nat.mod_lt n (mul_pos hq_pos hp)
  have hn_eq : n = r + q * (p * u) := by
    have h := Nat.div_add_mod n (q * p)
    dsimp [u, r]
    linarith
  have hdiv_eq : n / q = r / q + p * u := by
    conv_lhs => rw [hn_eq]
    exact Nat.add_mul_div_left r (p * u) hq_pos
  have hrq_lt : r / q < p := by
    by_contra hge
    have h1 : q * p ≤ q * (r / q) := Nat.mul_le_mul_left q (by omega)
    have h2 : q * (r / q) ≤ r := Nat.mul_div_le r q
    omega
  have hmod_eq : (n / q) % p = r / q := by
    rw [hdiv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrq_lt]
  have hdig' : p ≤ 2 * (r / q) := by
    dsimp [q] at hmod_eq
    rwa [hmod_eq] at hdig
  have hmul1 : q * p ≤ q * (2 * (r / q)) := Nat.mul_le_mul_left q hdig'
  have hmul2 : q * (2 * (r / q)) = 2 * (q * (r / q)) := by ring
  have hmul3 : q * (r / q) ≤ r := Nat.mul_div_le r q
  rw [hpj]
  dsimp [r] at hmul1 hmul2 hmul3
  omega

end Scratch_E396WaveAR2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2.H1 :=
  Scratch_E396WaveAR2H1.prove_h1
