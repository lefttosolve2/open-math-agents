import OMAReductions.R_oeis_a060035_R1_H2_R1

/-!
Use the trailing ternary digits to restrict the even exponents, with a
uniform bound valid at every depth.
-/

namespace OMA.R_oeis_a060035_R1_H2_R1_H2_R1

open Classical

/-- Every odd power succeeds. At depth k+1, at most 2^k of any block of
3^k consecutive powers of four avoid the digit two in their suffix. -/
def H1 : Prop :=
  (∀ n : ℕ, Odd n → 2 ∈ Nat.digits 3 (2^n)) ∧
  (∀ k B : ℕ, ((Finset.range (3^k)).filter
    (fun i => 2 ∉ (Nat.digits 3 (4^(B+i))).take (k+1))).card ≤ 2^k)

/-- The remaining even exponents survive the thirteen-digit suffix test. -/
def H2 : Prop :=
  ∀ m : ℕ, 148 < 2*m → 2 ∉ (Nat.digits 3 (4^m)).take 13 →
    2 ∈ Nat.digits 3 (4^m)

theorem main : H1 → H2 → OMA.R_oeis_a060035_R1_H2_R1.H2 := by
  intro sieve residual n hn
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    have hn' : 148 < 2*m := by omega
    have hpow : 2^n = 4^m := by rw [show n = 2*m by omega, pow_mul]; norm_num
    rw [hpow]
    by_cases h : 2 ∈ (Nat.digits 3 (4^m)).take 13
    · exact List.mem_of_mem_take h
    · exact residual m hn' h
  · exact sieve.1 n ho

end OMA.R_oeis_a060035_R1_H2_R1_H2_R1
