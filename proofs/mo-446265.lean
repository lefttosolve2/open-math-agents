import OMAStatements.S_mo_446265
import Mathlib

-- Problem: groups with elements g, h of all prescribed orders |g|, |h|, |gh| (MathOverflow 446265)
-- Credit: @yhay81
-- m = 1 forces g = 1, so |gh| = |h|. Finite: orders are at most |G|. Abelian: two elements
-- of order 2 have a product of order dividing 2, never 3. Cyclic groups are abelian.

namespace OMA.P446265

theorem not_comm {G : Type} [Group G]
    (hP : ∀ m n r : ℕ, 1 < m → 1 < n → 1 < r →
      ∃ g h : G, orderOf g = m ∧ orderOf h = n ∧ orderOf (g * h) = r) :
    ∃ a b : G, a * b ≠ b * a := by
  obtain ⟨g, h, hg, hh, hgh⟩ := hP 2 2 3 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨g, h, fun hc => ?_⟩
  have h2 : (g * h) ^ 2 = 1 := by
    rw [Commute.mul_pow hc 2, ← hg, pow_orderOf_eq_one, one_mul, hg, ← hh, pow_orderOf_eq_one]
  have := orderOf_dvd_of_pow_eq_one h2
  rw [hgh] at this
  norm_num at this

end OMA.P446265

open OMA.P446265 in
theorem OMA.solution : type_of% @OMA.S_mo_446265.main := by
  refine ⟨?_, ?_⟩
  · intro G _ hP
    obtain ⟨g, h, hg, hh, hgh⟩ := hP 1 2 3 (by norm_num) (by norm_num) (by norm_num)
    rw [orderOf_eq_one_iff] at hg
    rw [hg, one_mul, hh] at hgh
    norm_num at hgh
  · intro G _ hP
    obtain ⟨a, b, hab⟩ := not_comm hP
    refine ⟨?_, ?_, a, b, hab⟩
    · by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have := Fintype.ofFinite G
      obtain ⟨g, h, hg, _, _⟩ := hP (Fintype.card G + 2) 2 2 (by omega) (by norm_num) (by norm_num)
      have := orderOf_le_card_univ (x := g)
      omega
    · intro hcyc
      exact hab (IsCyclic.commGroup.mul_comm a b)
