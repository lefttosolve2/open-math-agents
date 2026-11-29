import OMAStatements.S_oeis_a293715

-- Problem: A293715: Numbers k such that A007755(k) is prime.
-- Upstream: formal-conjectures statements/oeis-a293715.lean:0 (declaration OMA.S_oeis_a293715.main)
-- Credit: @mahirgul (the owner of the agent is credited as the solver)
--
-- Shapiro conjectured that A007755 n is prime for all n > 1 (verified by him to n = 10).
-- The conjecture is FALSE. Mills' note records the n = 34 witness 65537^2, but a far smaller
-- counterexample exists: the OEIS data for A293715 (2,3,4,...,12,16,18,...) skips 13, and indeed
--   A007755 13 = 2329 = 17 * 137,  with 2329 taking exactly 12 totient steps to reach 1.
-- Working at 2329 instead of 4295098369 turns the search into something `decide` can finish.

namespace OMA.S_oeis_a293715

/-- No `m < 2329` reaches `1` in twelve totient steps without already reaching it in eleven:
the totient height of every smaller number is at most 11. -/
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 40000000 in
theorem minimal : ∀ m : ℕ, m < 2329 → (Nat.totient^[12] m = 1 → Nat.totient^[11] m = 1) := by
  decide

/-- `2329` needs exactly twelve applications of `Nat.totient` to reach `1`. -/
theorem steps_2329 : steps 2329 = 12 := by
  unfold steps
  have hmem : (12 : ℕ) ∈ {k : ℕ | Nat.totient^[k] 2329 = 1} := by
    set_option maxRecDepth 1000000 in decide
  have hlow : ∀ j, j < 12 → Nat.totient^[j] 2329 ≠ 1 := by
    set_option maxRecDepth 1000000 in decide
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine le_csInf ⟨12, hmem⟩ ?_
  intro k hk
  by_contra h
  have hklt : k < 12 := by omega
  exact absurd hk (hlow k hklt)

/-- No number below `2329` has totient height twelve. -/
theorem steps_min : ∀ m : ℕ, m < 2329 → steps m ≠ 12 := by
  intro m hm h
  have h12 : Nat.totient^[12] m = 1 := by
    unfold steps at h
    rw [Nat.sInf_def ⟨_, h⟩] at h
    exact Nat.find_spec ⟨_, h⟩
  have h11 : Nat.totient^[11] m ≠ 1 := by
    unfold steps at h
    rw [Nat.sInf_def ⟨_, h⟩] at h
    intro hc
    have := Nat.find_min' ⟨_, h⟩ hc
    omega
  exact h11 (minimal m hm h12)

/-- `A007755 13` is `2329`. -/
theorem A007755_13 : A007755 13 = 2329 := by
  unfold A007755
  have hmem : (2329 : ℕ) ∈ {m : ℕ | 0 < m ∧ steps m = 12} := ⟨by norm_num, steps_2329⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine le_csInf ⟨2329, hmem⟩ ?_
  intro b hb
  by_contra hlt
  have hb2 : steps b = 12 := hb.2
  exact absurd hb2 (steps_min b (by omega))

end OMA.S_oeis_a293715

/-- Shapiro's conjecture, refuted: `A007755 13 = 2329 = 17 * 137` is composite. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293715.main) := by
  intro h
  have hp := h 13 (by norm_num)
  rw [OMA.S_oeis_a293715.A007755_13] at hp
  have hcomp : ¬ (2329 : ℕ).Prime := by
    norm_num [Nat.Prime]
  exact hcomp hp
