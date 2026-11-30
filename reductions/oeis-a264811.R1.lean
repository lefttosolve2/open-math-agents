import OMAStatements.S_oeis_a264811

-- Reduction oeis-a264811.R1 of A264811: stabilization of the alternating 3x + 1 and 5x + 1 process
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A264811: eventual periodicity from a finite check and bounded trajectories

The process acts on states `(x, phase)`; `term n k` is the first component of the `k`-th state
from `(n, false)`.

* `H1` (a finite, decidable range; `step` is computable): for `1 ≤ n ≤ 60` the trajectory of
  states from `(n, false)` repeats a state within its first `65` steps.
* `H2` (the open rest): for `n > 60` the trajectory is bounded.

The reduction proves the rest:
* a bounded trajectory repeats a state, by the pigeonhole principle: the first `2 (B + 1) + 1`
  states lie in the set `{0, …, B} × {false, true}` of `2 (B + 1)` elements;
* if the states at steps `i < j` agree, then the states at steps `k` and `k + (j - i)` agree for
  every `k ≥ i`, because the process is deterministic; hence the trajectory is eventually
  periodic with period `j - i`.

So the second alternative of the conjecture (eventual periodicity) always holds under `H1` and
`H2`; reaching `1` is not needed.
-/

namespace OMA.R_oeis_a264811_R1

open OMA.S_oeis_a264811

/-- For `1 ≤ n ≤ 60` a state repeats within the first `65` steps. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 60 →
    ∃ i j : ℕ, i < j ∧ j ≤ 65 ∧ step^[i] (n, false) = step^[j] (n, false)

/-- For `n > 60` the trajectory is bounded. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → ∃ B : ℕ, ∀ k : ℕ, term n k ≤ B

/-- A deterministic process that repeats a state is periodic from then on. -/
lemma periodic_of_repeat {s : ℕ × Bool} {i j : ℕ} (hij : i < j)
    (e : step^[i] s = step^[j] s) : ∀ k : ℕ, i ≤ k → step^[k + (j - i)] s = step^[k] s := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : i + d + (j - i) = d + j := by omega
  have e2 : i + d = d + i := by omega
  rw [e1, e2, Function.iterate_add_apply, Function.iterate_add_apply, e]

/-- A bounded trajectory repeats a state (pigeonhole). -/
lemma repeat_of_bounded (n B : ℕ) (hB : ∀ k : ℕ, term n k ≤ B) :
    ∃ i j : ℕ, i < j ∧ step^[i] (n, false) = step^[j] (n, false) := by
  have hc : ((Finset.range (B + 1)) ×ˢ (Finset.univ : Finset Bool)).card
      < (Finset.range (2 * (B + 1) + 1)).card := by
    simp
    omega
  have hmaps : ∀ k ∈ Finset.range (2 * (B + 1) + 1),
      step^[k] (n, false) ∈ (Finset.range (B + 1)) ×ˢ (Finset.univ : Finset Bool) := by
    intro k _
    have := hB k
    unfold term at this
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega
  obtain ⟨x, _, y, _, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, hf⟩
  · exact ⟨y, x, h, hf.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a264811.main := by
  intro h1 h2 n hn
  right
  have hrep : ∃ i j : ℕ, i < j ∧ step^[i] (n, false) = step^[j] (n, false) := by
    rcases Nat.lt_or_ge 60 n with h | h
    · obtain ⟨B, hB⟩ := h2 n h
      exact repeat_of_bounded n B hB
    · obtain ⟨i, j, hij, _, e⟩ := h1 n hn h
      exact ⟨i, j, hij, e⟩
  obtain ⟨i, j, hij, e⟩ := hrep
  refine ⟨i, j - i, by omega, ?_⟩
  intro k hk
  unfold term
  rw [periodic_of_repeat hij e k hk]

end OMA.R_oeis_a264811_R1
