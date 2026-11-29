import OMAStatements.S_oeis_a266685
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a266685

private lemma card_zmod_quot_zmultiples (N m : ℕ) [NeZero N] :
    Nat.card (ZMod N ⧸ AddSubgroup.zmultiples (m : ZMod N)) = Nat.gcd N m := by
  have hlag := AddSubgroup.index_mul_card (AddSubgroup.zmultiples (m : ZMod N))
  have hcard : Nat.card (ZMod N) = N := by simp [Nat.card_eq_fintype_card, ZMod.card]
  have hord : Nat.card (AddSubgroup.zmultiples (m : ZMod N)) = N / Nat.gcd N m := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe m (NeZero.ne N)]
  rw [hcard, hord] at hlag
  have hdvd : Nat.gcd N m ∣ N := Nat.gcd_dvd_left N m
  have hpos : 0 < N / Nat.gcd N m :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hdvd) (Nat.gcd_pos_of_pos_left m (NeZero.pos N))
  have hmul : Nat.gcd N m * (N / Nat.gcd N m) = N := Nat.mul_div_cancel' hdvd
  rw [← AddSubgroup.index_eq_card]
  nlinarith

end OMA.S_oeis_a266685

theorem OMA.solution : type_of% @OMA.S_oeis_a266685.main := by
  intro n k hk
  unfold OMA.S_oeis_a266685.loops OMA.S_oeis_a266685.gcdAntidiagonal
  have : NeZero (2 * n + 3 + k) := ⟨by omega⟩
  rw [OMA.S_oeis_a266685.card_zmod_quot_zmultiples]
  have h1 : 2 * n + 3 + k = (k + 1) + 2 * (n + 1) := by omega
  rw [h1, Nat.gcd_add_self_left, Nat.gcd_comm]
  have h2 : 2 * n + 2 - (k + 1) + (k + 1) = 2 * (n + 1) := by omega
  conv_lhs => rw [← h2]
  rw [Nat.gcd_add_self_left]
