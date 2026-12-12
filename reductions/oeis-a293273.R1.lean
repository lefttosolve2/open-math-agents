import OMAStatements.S_oeis_a293273

/-!
# Divisibility witnesses from gaps in Recamán's sequence

Source: https://oeis.org/A293273
Credit: @tyagishubham177

Based on @yuka30240's alternating-pair observation in the A293273 desk notes.
A gap of length L just below a value x at time t, with x ≤ t, forces
a descending run on every second step. Its first m values contain a
multiple of m. Taking L larger than the original index also guarantees
that the witness is later, even when the remainder is zero.
-/

namespace OMA.R_oeis_a293273_R1

open OMA.S_oeis_a293273

/-- The global question is whether gaps of arbitrary length occur at low values. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ t x : ℕ, recaman t = x ∧ L ≤ x ∧ x ≤ t ∧
    ∀ y : ℕ, x - L ≤ y → y < x → y ∉ recamanRev t

/-- A local consequence of the greedy rule on a previously unvisited interval. -/
def H2 : Prop :=
  ∀ t x L : ℕ, recaman t = x → L ≤ x → x ≤ t →
    (∀ y : ℕ, x - L ≤ y → y < x → y ∉ recamanRev t) →
    ∀ i : ℕ, i ≤ L → recaman (t + 2 * i) = x - i

lemma history_step (t : ℕ) :
    recamanRev (t + 1) =
      if t + 1 ≤ recaman t ∧ recaman t - (t + 1) ∉ recamanRev t then
        (recaman t - (t + 1)) :: recamanRev t
      else (recaman t + (t + 1)) :: recamanRev t := by
  rw [recamanRev] <;> rfl

lemma zero_visited (t : ℕ) : 0 ∈ recamanRev t := by
  induction t with
  | zero => simp [recamanRev]
  | succ t ih =>
    rw [history_step]
    split <;> simp [ih]

lemma term_pos (n : ℕ) (hn : 1 ≤ n) : 0 < recaman n := by
  cases n with
  | zero => omega
  | succ t =>
    unfold recaman
    rw [history_step]
    split
    · rename_i h
      change 0 < recaman t - (t + 1)
      exact Nat.pos_of_ne_zero fun he => h.2 (by rw [he]; exact zero_visited t)
    · change 0 < recaman t + (t + 1)
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293273.main := by
  intro gaps descent n hn
  obtain ⟨t, x, hx, hL, hlow, hfresh⟩ := gaps (n + recaman n)
  have hr := Nat.mod_lt x (term_pos n hn)
  refine ⟨t + 2 * (x % recaman n), by omega, by omega, ?_⟩
  rw [descent t x (n + recaman n) hx hL hlow hfresh (x % recaman n) (by omega)]
  refine ⟨x / recaman n, ?_⟩
  have := Nat.mod_add_div x (recaman n)
  omega

end OMA.R_oeis_a293273_R1
