import OMAReductions.R_oeis_a240824_R1

/-!
At indices divisible by three, the delay-three and delay-six recurrence
contains a smaller copy of a two-delay Hofstadter recurrence. Compute this
subsequence separately, then use it as input at the other two residue classes.
For each computation, it remains to show that its recursive offsets are valid.
-/

namespace OMA.R_oeis_a240824_R1_H1_R1

open OMA.S_oeis_a240824

/-- The unscaled sequence at multiples of three. An invalid recursive call
contributes zero so this equation defines a total function independently of H1. -/
private def q (k : ℕ) : ℕ :=
  if k ≤ 2 then k
  else
    let x := q (k - 1)
    let y := q (k - 2)
    (if 0 < x ∧ x < k then q (k - x) else 0) +
      (if 0 < y ∧ y < k then q (k - y) else 0)
termination_by k
decreasing_by all_goals omega

/-- Use the smaller recurrence on multiples of three. On the other residue
classes the original recursive calls are only made at strictly smaller indices. -/
private def candidate (n : ℕ) : ℕ :=
  if n ≤ 6 then n
  else if n % 3 = 0 then 3 * q (n / 3)
  else
    let x := candidate (n - 3)
    let y := candidate (n - 6)
    (if 0 < x ∧ x < n then candidate (n - x) else 0) +
      (if 0 < y ∧ y < n then candidate (n - y) else 0)
termination_by n
decreasing_by all_goals omega

/-- The seeds of the smaller recurrence. -/
theorem q_seed {k : ℕ} (hk : k ≤ 2) : q k = k := by
  rw [q, if_pos hk]

/-- The smaller recurrence, with each recursive call guarded separately. -/
theorem q_step {k : ℕ} (hk : 2 < k) :
    q k = (if 0 < q (k - 1) ∧ q (k - 1) < k then q (k - q (k - 1)) else 0) +
      (if 0 < q (k - 2) ∧ q (k - 2) < k then q (k - q (k - 2)) else 0) := by
  rw [q, if_neg (not_le.mpr hk)]

/-- The original sequence is initialized by the identity through index six. -/
theorem candidate_seed {n : ℕ} (hn : n ≤ 6) : candidate n = n := by
  rw [candidate, if_pos hn]

/-- At multiples of three the candidate is three times the smaller sequence. -/
theorem candidate_mul_three (k : ℕ) : candidate (3 * k) = 3 * q k := by
  rw [candidate]
  by_cases hk : k ≤ 2
  · rw [if_pos (by omega), q_seed hk]
  · rw [if_neg (by omega), if_pos (by omega), show 3 * k / 3 = k by omega]

/-- The guarded recurrence on the other two residue classes. -/
theorem candidate_step {n : ℕ} (hn : 6 < n) (hdiv : n % 3 ≠ 0) :
    candidate n =
      (if 0 < candidate (n - 3) ∧ candidate (n - 3) < n then
        candidate (n - candidate (n - 3)) else 0) +
      (if 0 < candidate (n - 6) ∧ candidate (n - 6) < n then
        candidate (n - candidate (n - 6)) else 0) := by
  rw [candidate, if_neg (not_le.mpr hn), if_neg hdiv]

/-- The recursive offsets of the smaller two-delay Hofstadter recurrence
are valid at every index after its seeds. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 < k → (0 < q (k - 1) ∧ q (k - 1) < k) ∧
    (0 < q (k - 2) ∧ q (k - 2) < k)

/-- The recursive offsets of the coupled recurrence are valid at the indices
outside the multiples of three. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 < n → n % 3 ≠ 0 →
    (0 < candidate (n - 3) ∧ candidate (n - 3) < n) ∧
      (0 < candidate (n - 6) ∧ candidate (n - 6) < n)

/-- The two validity checks suffice to realize the original recurrence. -/
theorem main : H1 → H2 → OMA.R_oeis_a240824_R1.H1 := by
  intro hq hc
  refine ⟨candidate, ?_, ?_⟩
  · intro n _ hn
    exact candidate_seed hn
  · intro n hn
    by_cases hdiv : n % 3 = 0
    · let k := n / 3
      have heq : n = 3 * k := by dsimp [k]; omega
      have hk : 2 < k := by omega
      obtain ⟨hx, hy⟩ := hq k hk
      have hxval : candidate (n - 3) = 3 * q (k - 1) := by
        rw [show n - 3 = 3 * (k - 1) by omega, candidate_mul_three]
      have hyval : candidate (n - 6) = 3 * q (k - 2) := by
        rw [show n - 6 = 3 * (k - 2) by omega, candidate_mul_three]
      refine ⟨by rw [hxval]; omega, by rw [hyval]; omega, ?_⟩
      rw [hxval, hyval, heq, ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib,
        candidate_mul_three, candidate_mul_three, candidate_mul_three, ← Nat.mul_add]
      congr 1
      conv_lhs => rw [q_step hk, if_pos hx, if_pos hy]
    · obtain ⟨hx, hy⟩ := hc n hn hdiv
      refine ⟨hx.2, hy.2, ?_⟩
      conv_lhs => rw [candidate_step hn hdiv, if_pos hx, if_pos hy]

end OMA.R_oeis_a240824_R1_H1_R1
