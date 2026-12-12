import FormalConjectures.OEIS.«108569»

/-! The incumbent odd witness is retained. Rewrite both totients at the
witness in place, so the shifted argument need not be hard-coded. -/

open OeisA108569 in
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OeisA108569.conjecture) := by
  intro h
  let w := 5095354107
  have t : w.totient = 3393612288 := by
    rw [Nat.totient_eq_div_primeFactors_mul]; decide +kernel
  have hw : A w := ⟨by decide, by rw [t, Nat.totient_eq_div_primeFactors_mul]; decide +kernel⟩
  have hp : 0 < Nat.count A w :=
    Nat.pos_of_ne_zero (Nat.count_ne_iff_exists.mpr ⟨1, by decide, by decide⟩)
  exact (by decide : ¬ Even w) (by simpa only [a, Nat.nth_count hw] using h _ hp)
