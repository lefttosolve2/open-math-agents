import OMAReductions.R_oeis_a376478_R1_H2_R1_H1_R1

/-!
For each remaining prime r, reduce the equation modulo an explicit integer.
The pairs (p^e, σ(p^e)), for e ≥ 1, follow the recurrence (x,y) ↦ (px,py+1).
Three checked cycles cover every exponent, and their finite product contains
no solution to the equation.

Credit: @Tina-Sprant
-/

open ArithmeticFunction OMA.R_oeis_a376478_R1_H2_R1_H1_R1
open scoped ArithmeticFunction.sigma

namespace GrahamTriple

private def advance {M : ℕ} (p : ZMod M) (xy : ZMod M × ZMod M) :=
  (p*xy.1, p*xy.2+1)

private def state {M : ℕ} (p : ZMod M) : ℕ → ZMod M × ZMod M
  | 0 => (p,p+1)
  | e+1 => advance p (state p e)

private theorem state_eq {p : ℕ} (hp : p.Prime) (M e : ℕ) :
    state (p : ZMod M) e =
      ((↑(p^(e+1)) : ZMod M), (↑(σ 1 (p^(e+1))) : ZMod M)) := by
  induction e with
  | zero =>
    rw [sigma_succ hp]
    simp [state]
  | succ e ih =>
    rw [state,ih,sigma_succ hp (e+1)]
    simp [advance,pow_succ,mul_comm]

private theorem cover {M L : ℕ} (p : ZMod M) (hL : 0 < L)
    (cycle : state p L = state p 0) (e : ℕ) :
    ∃ i : Fin L, state p e = state p i.val := by
  induction e with
  | zero => exact ⟨⟨0,hL⟩,rfl⟩
  | succ e ih =>
    obtain ⟨i,hi⟩ := ih
    have next : state p (e+1) = state p (i.val+1) := congrArg (advance p) hi
    by_cases inside : i.val+1 < L
    · exact ⟨⟨i.val+1,inside⟩,next⟩
    · have endpt : i.val+1 = L := by have := i.isLt; omega
      rw [endpt] at next
      exact ⟨⟨0,hL⟩,next.trans cycle⟩

private abbrev Certificate (r M A B C : ℕ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧
  state (5 : ZMod M) A = state 5 0 ∧
  state (7 : ZMod M) B = state 7 0 ∧
  state (r : ZMod M) C = state r 0 ∧
  ∀ (i : Fin A) (j : Fin B) (k : Fin C),
    let x := state (5 : ZMod M) i.val
    let y := state (7 : ZMod M) j.val
    let z := state (r : ZMod M) k.val
    2*x.2*y.2*z.2+1 ≠ 3*x.1*y.1*z.1

private theorem each {r M A B C : ℕ} (hr : r.Prime) (hr7 : 7 < r)
    (certificate : Certificate r M A B C) (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    2 * σ 1 (5^a*7^b*r^c) + 1 ≠ 3*(5^a*7^b*r^c) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨hA,hB,hC,cycle5,cycle7,cycleR,excl⟩ := certificate
  obtain ⟨i,hi⟩ := cover _ hA cycle5 a
  obtain ⟨j,hj⟩ := cover _ hB cycle7 b
  obtain ⟨k,hk⟩ := cover _ hC cycleR c
  intro eqn
  rw [sigma_three (by decide : Nat.Prime 5) (by decide : Nat.Prime 7) hr
    (by decide) hr7] at eqn
  have cast := congrArg (fun n : ℕ => (n : ZMod M)) eqn
  push_cast at cast
  have original :
      2*(state (5 : ZMod M) a).2*(state (7 : ZMod M) b).2*(state (r : ZMod M) c).2+1 =
      3*(state (5 : ZMod M) a).1*(state (7 : ZMod M) b).1*(state (r : ZMod M) c).1 := by
    rw [show (5 : ZMod M) = ((5 : ℕ) : ZMod M) by norm_num,
      show (7 : ZMod M) = ((7 : ℕ) : ZMod M) by norm_num,
      state_eq (by decide : Nat.Prime 5),state_eq (by decide : Nat.Prime 7),state_eq hr]
    push_cast
    simpa only [mul_assoc] using cast
  rw [hi,hj,hk] at original
  exact excl i j k original

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem verified : H1 := by
  intro r hr a b c ha hb hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with h|h|h|h|h|h|h <;> subst r
  · exact each (by decide) (by decide) (by decide +kernel : Certificate 11 399 18 3 6) a b c ha hb hc
  · exact each (by decide) (by decide) (by decide +kernel : Certificate 13 65 4 12 4) a b c ha hb hc
  · exact each (by decide) (by decide) (by decide +kernel : Certificate 17 399 18 3 18) a b c ha hb hc
  · exact each (by decide) (by decide) (by decide +kernel : Certificate 19 19 9 3 1) a b c ha hb hc
  · exact each (by decide) (by decide) (by decide +kernel : Certificate 23 195 4 12 12) a b c ha hb hc
  · exact each (by decide) (by decide) (by decide +kernel : Certificate 29 1360 16 16 16) a b c ha hb hc
  · exact each (by decide) (by decide) (by decide +kernel : Certificate 31 93 6 15 3) a b c ha hb hc

end GrahamTriple

theorem OMA.solution : OMA.R_oeis_a376478_R1_H2_R1_H1_R1.H1 := GrahamTriple.verified

