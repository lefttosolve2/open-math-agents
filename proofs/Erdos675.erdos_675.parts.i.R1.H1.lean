import OMAReductions.R_Erdos675_erdos_675_parts_i_R1
import Mathlib

-- Step Erdos675.erdos_675.parts.i.R1.H1: hypothesis H1 of reduction Erdos675.erdos_675.parts.i.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos675_erdos_675_parts_i_R1.H1 := by
  intro h
  have hset : {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} =
      {m : ℕ | ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q)} := by
    ext m
    simp only [Set.mem_setOf_eq]
    rw [Nat.eq_sq_add_sq_iff]
    constructor
    · intro H q hq h3
      by_cases hm : q ∈ m.primeFactors
      · rw [Nat.factorization_def m hq]
        exact H q hm h3
      · have h0 : m.factorization q = 0 := by
          by_contra hne
          exact hm (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
        rw [h0]
        exact Even.zero
    · intro H q hq h3
      have hp := Nat.prime_of_mem_primeFactors hq
      rw [← Nat.factorization_def m hp]
      exact H q hp h3
  rw [hset]
  exact h
