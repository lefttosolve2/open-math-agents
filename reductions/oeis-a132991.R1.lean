import OMAStatements.S_oeis_a132991
import Mathlib

namespace OMA.R_oeis_a132991_R1

open OMA.S_oeis_a132991

/-- The 11th term of A132988 is 16 (finite computation). -/
def H1 : Prop := b 11 = 16

/-- The trajectory never takes the value 16. -/
def H2 : Prop := ∀ n : ℕ, a n ≠ 16

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132991.main := by
  rintro H1 H2 ⟨p, hp, h⟩
  have h0 := h 0
  rw [zero_add] at h0
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hS : sInf {m : ℕ | 0 < m ∧ b m = a q} = 11 := h0
  have hne : {m : ℕ | 0 < m ∧ b m = a q}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hc, Nat.sInf_empty] at hS
    omega
  have hm := Nat.sInf_mem hne
  rw [hS] at hm
  exact H2 q (by rw [← hm.2]; exact H1)

end OMA.R_oeis_a132991_R1
