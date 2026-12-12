import OMAReductions.R_oeis_a096303_R1

namespace OMA.R_oeis_a096303_R1_H2_R1
open OMA.S_oeis_a096303

/-- At arbitrarily large scales, the first k seeds of the offset map coalesce
before reaching 2^k. Each fixed scale is a finite computation. -/
def H1 : Prop := ∀ B : ℕ, ∃ k ≥ B, ∃ z < 2^k,
  ∀ x < k, ∃ j : ℕ, (fun u => step u + 1)^[j] x = z

/-- A synchronized window captures every positive original seed below the cut. -/
def H2 : Prop := ∀ k z : ℕ, z < 2^k →
  (∀ x < k, ∃ j : ℕ, (fun u => step u + 1)^[j] x = z) →
  ∀ n : ℕ, 0 < n → n < 2^k → ∃ i : ℕ, step^[i] n = 2^k+z

theorem main : H1 → H2 → OMA.R_oeis_a096303_R1.H2 := by
  intro scales capture n hn
  obtain ⟨k,hk,z,hz,sync⟩ := scales (n+1)
  have big := Nat.lt_two_pow_self (n:=k)
  obtain ⟨i,hi⟩ := capture k z hz sync n (by omega) (by omega)
  obtain ⟨j,hj⟩ := capture k z hz sync 1 (by decide) (by omega)
  exact ⟨i,j,hi.trans hj.symm⟩

end OMA.R_oeis_a096303_R1_H2_R1
