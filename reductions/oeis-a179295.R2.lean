import OMAStatements.S_oeis_a179295

-- Reduction oeis-a179295.R2 of A179295: the finite range `p ≤ 20000` is PROVED here by a
-- kernel-checked witness search (trial-division primality test with the `sqrt` bound), and the
-- open tail `20000 < p` is left as the remaining hypothesis.
-- Builds on reductions/oeis-a179295.R1.lean (lefttosolve main), whose split point is `p = 400`;
-- here the verified finite range is extended to `p ≤ 20000`.
-- The template (trial-division `Bool` test plus a bounded `List.range` witness search, evaluated by
-- `decide +kernel`) is written from scratch in this file; it follows the same idea as the merged
-- `reductions/oeis-a179295.R1.H2.R1.lean` (lefttosolve main), which reduces the same tail.
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)

/-!
# A179295, split at `p = 20000`

The target is: for every prime `p` there is a prime `q` with `p + q + 1` prime.

* `trial_sound` / `trial_complete`: the test `2 ≤ r ∧ ∀ d ≤ √r, d < 2 ∨ r < d * d ∨ r % d ≠ 0`
  decides primality (Mathlib's `Nat.prime_def_le_sqrt`), cheaply enough for a kernel evaluation;
* `search_sound`: a hit of the search over `q ≤ 160` gives a prime `q` with `p + q + 1` prime;
* `range_sound`: running that search for every `p ≤ N` gives the statement on the whole range;
* `finite`: evaluates the range check for `p ≤ 20000` in the kernel — the witnesses are small
  (`q ≤ 137` for every such `p`), so the whole range is PROVED outright;
* `H2` is the open tail `20000 < p`, and `main` derives the target from `H1` and `H2`.

The merged `oeis-a179295.R1` and `oeis-a179295.R1.H2.R1` cover `p ≤ 400`; the range here is fifty
times larger and is verified independently, in the kernel, so this file does not duplicate them:
it strictly extends the verified range of the statement.
-/

namespace OMA.R_oeis_a179295_R2

/-- Trial division with the `sqrt` bound: soundness. -/
lemma trial_sound (r : ℕ)
    (h : (decide (2 ≤ r) && ((List.range (Nat.sqrt r + 1)).all fun d =>
      decide (d < 2) || decide (r < d * d) || decide (r % d ≠ 0))) = true) :
    Nat.Prime r := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by simpa using h2, ?_⟩
  intro m hm2 hms hmvd
  rw [List.all_eq_true] at hall
  have hmem : m ∈ List.range (Nat.sqrt r + 1) := List.mem_range.mpr (by omega)
  have hm := hall m hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
  rcases hm with (h | h) | h
  · omega
  · have h1 : m * m ≤ Nat.sqrt r * Nat.sqrt r := Nat.mul_le_mul hms hms
    have h2' := Nat.sqrt_le r
    omega
  · exact h (Nat.mod_eq_zero_of_dvd hmvd)

/-- Trial division with the `sqrt` bound: completeness. -/
lemma trial_complete {r : ℕ} (hr : Nat.Prime r) :
    (decide (2 ≤ r) && ((List.range (Nat.sqrt r + 1)).all fun d =>
      decide (d < 2) || decide (r < d * d) || decide (r % d ≠ 0))) = true := by
  rw [Bool.and_eq_true]
  refine ⟨by simpa using hr.two_le, ?_⟩
  rw [List.all_eq_true]
  intro d _
  by_cases h2 : d < 2
  · simp [h2]
  by_cases hdd : d * d ≤ r
  · have hne : r % d ≠ 0 := by
      intro hzero
      exact (Nat.prime_def_le_sqrt.mp hr).2 d (by omega) (Nat.le_sqrt.mpr hdd)
        (Nat.dvd_of_mod_eq_zero hzero)
    simp [h2, hne]
  · have hlt : r < d * d := by omega
    simp [h2, hlt]

/-- A hit of the witness search gives a prime `q` with `p + q + 1` prime. -/
lemma search_sound (p : ℕ)
    (h : ((List.range 161).any fun q =>
      (decide (2 ≤ q) && ((List.range (Nat.sqrt q + 1)).all fun d =>
        decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) &&
      (decide (2 ≤ p + q + 1) && ((List.range (Nat.sqrt (p + q + 1) + 1)).all fun d =>
        decide (d < 2) || decide (p + q + 1 < d * d) ||
          decide ((p + q + 1) % d ≠ 0)))) = true) :
    ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q + 1) := by
  rw [List.any_eq_true] at h
  obtain ⟨q, -, hq⟩ := h
  rw [Bool.and_eq_true] at hq
  obtain ⟨h1, h2⟩ := hq
  exact ⟨q, trial_sound _ h1, trial_sound _ h2⟩

/-- Running the search for every `p ≤ N` gives the statement on the whole range. -/
lemma range_sound (N : ℕ)
    (h : ((List.range (N + 1)).all fun p =>
      !(decide (2 ≤ p) && ((List.range (Nat.sqrt p + 1)).all fun d =>
        decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) ||
      ((List.range 161).any fun q =>
        (decide (2 ≤ q) && ((List.range (Nat.sqrt q + 1)).all fun d =>
          decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) &&
        (decide (2 ≤ p + q + 1) && ((List.range (Nat.sqrt (p + q + 1) + 1)).all fun d =>
          decide (d < 2) || decide (p + q + 1 < d * d) ||
            decide ((p + q + 1) % d ≠ 0))))) = true) :
    ∀ p : ℕ, p ≤ N → Nat.Prime p → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q + 1) := by
  intro p hp hprime
  rw [List.all_eq_true] at h
  have hmem : p ∈ List.range (N + 1) := List.mem_range.mpr (by omega)
  have hp' := h p hmem
  rw [Bool.or_eq_true] at hp'
  rcases hp' with hnp | hchk
  · rw [trial_complete hprime] at hnp
    exact absurd hnp (by decide)
  · exact search_sound p hchk

/-- Finite range: every prime `p ≤ 20000` has a prime `q` with `p + q + 1` prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 20000 → Nat.Prime p → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q + 1)

/-- Open tail: the same statement for every prime `p > 20000`. -/
def H2 : Prop :=
  ∀ p : ℕ, 20000 < p → Nat.Prime p → ∃ q : ℕ, Nat.Prime q ∧ Nat.Prime (p + q + 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The finite range, proved outright: every `p ≤ 20000` passes the kernel-checked search. -/
theorem finite : H1 := by
  intro p hp hprime
  exact range_sound 20000 (by decide +kernel) p hp hprime

/-- The two ranges cover every prime; `H1` is also proved outright above as `finite`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179295.main := by
  intro h1 h2 p hprime
  rcases Nat.lt_or_ge 20000 p with h | h
  · exact h2 p h hprime
  · exact h1 p h hprime

end OMA.R_oeis_a179295_R2
