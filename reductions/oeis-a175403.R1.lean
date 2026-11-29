import OMAStatements.S_oeis_a175403
import Mathlib

namespace OMA.R_oeis_a175403_R1

open OMA.S_oeis_a175403

/-- The iteration count of a number is unique. -/
def H1 : Prop := ∀ y a b : ℕ, Needs y a → Needs y b → a = b

/-- If m needs n+1 iterations, then step m needs n iterations. -/
def H2 : Prop := ∀ m n : ℕ, Needs m (n + 1) → Needs (step m) n

/-- Values of step that survive two more steps at two or more digits are bounded. -/
def H3 : Prop := ∃ B : ℕ, ∀ r : ℕ, 10 ≤ step r → 10 ≤ step (step r) → step r ≤ B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a175403.main := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  have hsub : {n : ℕ | ∃ m, Needs m n} ⊆
      {n : ℕ | n ≤ 2} ∪ ⋃ y ∈ Set.Iic B, {n : ℕ | 1 ≤ n ∧ Needs y (n - 1)} := by
    rintro n ⟨m, hm⟩
    by_cases hn : n ≤ 2
    · left; exact hn
    · right
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hy := h2 m (k + 2) hm
      have a : 10 ≤ step m := hm.2 1 (by omega)
      have b : 10 ≤ step (step m) := hm.2 2 (by omega)
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_setOf_eq]
      exact ⟨step m, hB m a b, by omega, by simpa using hy⟩
  refine Set.Finite.subset (Set.Finite.union (Set.finite_le_nat 2)
    (Set.Finite.biUnion (Set.finite_Iic B) fun y _ => ?_)) hsub
  apply Set.Subsingleton.finite
  intro a ha b hb
  have := h1 y _ _ ha.2 hb.2
  have := ha.1
  have := hb.1
  omega

end OMA.R_oeis_a175403_R1
