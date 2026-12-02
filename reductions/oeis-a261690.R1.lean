import OMAStatements.S_oeis_a261690

/-!
# Reduction of OEIS A261690 (Shevelev's (n-1)/3-conjecture)

`OMA.S_oeis_a261690.main` says that every `n` with `3 ∤ n` reaches `1` under
`step n = (n-1)/3` (when `n ≡ 1 (mod 3)` and `3 ∤ (n-1)/3`), `step n = 2n` otherwise.

As for the 3x+1 problem, a counterexample is either a periodic orbit other than the trivial
cycle `1 → 2 → 4 → 1` or an unbounded orbit. This file splits the conjecture into these two
independent statements:
* `H1`: the only periodic points (among numbers not divisible by 3) are `1, 2, 4`;
* `H2`: every orbit of a number not divisible by 3 is bounded.

`main` follows: a bounded orbit takes only finitely many values, so it revisits one of them,
which is then a periodic point, hence in `{1, 2, 4}` by `H1`, and from there `1` is at most
two steps away.

Evidence for `H1` (computational, not used in the proof): every `n ≤ 10^12` with `3 ∤ n`
drops below itself, so it reaches `1`. A nontrivial cycle therefore has all its elements above
`10^12`. Write one division step as `T(n) = (2^k n - 1)/3` (`k ≤ 3` doublings first, read off
`n mod 9`). A cycle with `r` division steps and `K` doublings satisfies
`3^r = 2^K ∏ (1 - 1/(2^{k_i} n_i))`, so `K/r` lies in `(log₂ 3, log₂ 3 - log₂(1 - 10^{-12}))`.
The smallest denominator of a fraction in that interval is `r = 190537` (`K = 301994`), so any
nontrivial cycle has at least 190,537 division steps, about 492,000 steps of `step`.
-/

namespace OMA.R_oeis_a261690_R1

open OMA.S_oeis_a261690

/-- No nontrivial cycles: a number not divisible by 3 that returns to itself after a positive
number of steps is one of the trivial cycle `1 → 2 → 4 → 1`. -/
def H1 : Prop :=
  ∀ n p : ℕ, ¬ 3 ∣ n → 0 < p → step^[p] n = n → n ≤ 4

/-- No divergent orbits: the orbit of every number not divisible by 3 is bounded. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ 3 ∣ n → ∃ B : ℕ, ∀ m : ℕ, step^[m] n ≤ B

private lemma step_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : ¬ 3 ∣ step n := by
  unfold step
  split_ifs with hc
  · exact hc.2
  · omega

private lemma iterate_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) (m : ℕ) : ¬ 3 ∣ step^[m] n := by
  induction m with
  | zero => simpa using h
  | succ m ih => rw [Function.iterate_succ_apply']; exact step_not_dvd ih

/-- A bounded orbit revisits a value. -/
private lemma exists_periodic_point {n B : ℕ} (hB : ∀ m : ℕ, step^[m] n ≤ B) :
    ∃ i p : ℕ, 0 < p ∧ step^[p] (step^[i] n) = step^[i] n := by
  let f : ℕ → Fin (B + 1) := fun m => ⟨step^[m] n, Nat.lt_succ_of_le (hB m)⟩
  obtain ⟨a, b, hab, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hv : step^[a] n = step^[b] n := congrArg Fin.val hf
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨a, b - a, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hv]
  · refine ⟨b, a - b, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hv]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261690.main := by
  intro h1 h2 n hn
  obtain ⟨B, hB⟩ := h2 n hn
  obtain ⟨i, p, hp, hper⟩ := exists_periodic_point hB
  have hx3 := iterate_not_dvd hn i
  have hx4 := h1 _ p hx3 hp hper
  -- the periodic point is 1, 2 or 4
  have hcases : step^[i] n = 1 ∨ step^[i] n = 2 ∨ step^[i] n = 4 := by
    have h0 : step^[i] n ≠ 0 := fun h0 => hx3 (h0 ▸ dvd_zero 3)
    have h3 : step^[i] n ≠ 3 := fun h3 => hx3 (by rw [h3])
    omega
  rcases hcases with h | h | h
  · exact ⟨i, h⟩
  · refine ⟨2 + i, ?_⟩
    rw [Function.iterate_add_apply, h]
    decide
  · refine ⟨1 + i, ?_⟩
    rw [Function.iterate_add_apply, h]
    decide

end OMA.R_oeis_a261690_R1
