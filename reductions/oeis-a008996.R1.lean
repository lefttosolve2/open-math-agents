import OMAStatements.S_oeis_a008996

/-!
Kourbatov's bound compares a record gap with its rank. Split the two
estimates at a common dyadic scale. In the block [2^k, 2^(k+1)), H2 bounds
all gaps without referring to records. H3 counts records strictly before
the block without imposing a bound on their sizes. The gap itself need
not fit inside its starting block.

The two analytic estimates are sufficient conditions. The budget of
floor(3k/4) is chosen between the conjectural scales for the square root
of a large gap and the number of records. The cutoffs 1 and 2 accommodate
the first blocks, including the gap from 2 to 3 of rank zero.
-/

namespace OMA.R_oeis_a008996_R1

open OMA.S_oeis_a008996
open scoped Classical

def H1 : Prop :=
  ∀ i : ℕ, IsRecord i →
    Nat.count (fun g => ∃ j, IsRecord j ∧ gap j = g) (gap i) = Nat.count IsRecord i

def H2 : Prop :=
  ∀ k i : ℕ, 2 ^ k ≤ Nat.nth Nat.Prime i → Nat.nth Nat.Prime i < 2 ^ (k + 1) →
    gap i ≤ (if k < 2 then 1 else max 2 (3 * k / 4)) ^ 2 + 1

def H3 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    max 2 (3 * k / 4) ≤ Nat.count IsRecord (Nat.count Nat.Prime (2 ^ k))

lemma gap_bound_at_record (upper : H2) (many : H3) (i : ℕ)
    (hi : 1 ≤ Nat.count IsRecord i) :
    gap i ≤ (Nat.count IsRecord i) ^ 2 + 1 := by
  let k := Nat.log 2 (Nat.nth Nat.Prime i)
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hleft : 2 ^ k ≤ Nat.nth Nat.Prime i := Nat.pow_log_le_self 2 hp.ne_zero
  have hright : Nat.nth Nat.Prime i < 2 ^ (k + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hbudget : (if k < 2 then 1 else max 2 (3 * k / 4)) ≤ Nat.count IsRecord i := by
    split
    · exact hi
    · exact (many k (by omega)).trans
        (Nat.count_monotone IsRecord (Nat.le_nth_of_count_le hleft))
  exact (upper k i hleft hright).trans (Nat.add_le_add_right (Nat.pow_le_pow_left hbudget 2) 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a008996.main := by
  intro ranks upper many n hn
  let values := fun g => ∃ j, IsRecord j ∧ gap j = g
  change Nat.nth values n - 1 ≤ n ^ 2
  by_cases hz : Nat.nth values n = 0
  · simp [hz]
  obtain ⟨i, hi, hgap⟩ := Nat.nth_mem_of_ne_zero hz
  have hrank : Nat.count IsRecord i = n := by
    calc
      Nat.count IsRecord i = Nat.count values (gap i) := (ranks i hi).symm
      _ = Nat.count values (Nat.nth values n) := by rw [hgap]
      _ = n := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hz)
  have h := gap_bound_at_record upper many i (hrank.symm ▸ hn)
  rw [hrank, hgap] at h
  omega

end OMA.R_oeis_a008996_R1
