import OMAReductions.R_oeis_a277338_R1

namespace LychrelFiniteWitnesses
open OMA.S_oeis_a277338

/-- Positive first-hit search. A palindrome at the starting number does not count. -/
def hits : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    let m := step n
    decide ((Nat.digits 10 m).reverse = Nat.digits 10 m) || hits fuel m

theorem hits_sound (fuel n : ℕ) (h : hits fuel n = true) :
    ∃ k : ℕ, 0 < k ∧ k ≤ fuel ∧ IsPal (step^[k] n) := by
  induction fuel generalizing n with
  | zero => simp [hits] at h
  | succ fuel ih =>
    simp only [hits, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with pal | tail
    · exact ⟨1, by decide, by omega, pal⟩
    · obtain ⟨k, hk, le, pal⟩ := ih _ tail
      exact ⟨k + 1, by omega, by omega, by simpa only [Function.iterate_succ_apply] using pal⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ n : Fin 295,
    n.val = 0 ∨ n.val = 196 ∨ hits 24 n.val = true := by decide +kernel

theorem finite_witnesses : OMA.R_oeis_a277338_R1.H1 := by
  intro n pos lt ne
  rcases checked ⟨n, lt⟩ with zero | seed | hit
  · exact (pos.ne' zero).elim
  · exact (ne seed).elim
  · exact hits_sound 24 n hit

end LychrelFiniteWitnesses

theorem OMA.solution : OMA.R_oeis_a277338_R1.H1 :=
  LychrelFiniteWitnesses.finite_witnesses
