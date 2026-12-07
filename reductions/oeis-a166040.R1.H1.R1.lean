import OMAReductions.R_oeis_a166040_R1

/-!
Odd ternary prime powers give explicit odd values of the Jacobi zero count.
The remaining values are those outside this family.
-/

namespace OMA.R_oeis_a166040_R1_H1_R1

open OMA.S_oeis_a166040

def H1 : Prop := ∀ k : ℕ, a (3*9^k/2)+1 = 2*9^k

def H2 : Prop :=
  ∀ m : ℕ, Odd m → (∀ k : ℕ, m+1 ≠ 2*9^k) → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → OMA.R_oeis_a166040_R1.H1 := by
  intro ternary remaining m hm
  by_cases h : ∃ k : ℕ, m+1=2*9^k
  · obtain ⟨k,hk⟩ := h
    have ha := ternary k
    exact ⟨3*9^k/2, by omega⟩
  · exact remaining m hm (fun k hk => h ⟨k,hk⟩)

end OMA.R_oeis_a166040_R1_H1_R1
