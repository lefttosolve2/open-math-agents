import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1

-- Reduction wp-are-there-infinitely-many-prime-quadruplets.R1.H2.R1 of step wp-are-there-infinitely-many-prime-quadruplets.R1.H2
-- Credit: @vovakirdan

/-!
On the four simultaneous cube-root sifted forms use the Liouville signs.
Write T, Q, C for the first three elementary symmetric functions of the
signs. The cubic score 4Q - 3C - 3T is 48 for four primes, -8 for two
primes, and zero otherwise. No four-point correlation is needed.

H1 and H2 are separate, open average estimates over the same rough sets.
There is no independence hypothesis. The final two algebraic lemmas explain
the degree choice: even exact pair moments at a moderate prime bias can be
matched without a single all-prime pattern. At independent moments the
cubic already has positive expectation for any prime bias above one half.
-/

namespace OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R1
open ArithmeticFunction Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private lemma prime_sign {p : ℕ} (h : p.Prime) : liouville p = -1 := by
  rw [liouville_apply h.ne_zero, cardFactors_apply_prime h, pow_one]

private lemma sign_cases {m : ℕ} (hm : 1 < m) (hr : m < m.minFac ^ 3) :
    (liouville m = -1 ∧ m.Prime) ∨ liouville m = 1 := by
  by_cases hp : m.Prime
  · exact Or.inl ⟨prime_sign hp,hp⟩
  obtain ⟨s,hs,_,eq⟩ := semiprime_of_rough_composite hm hp hr
  have hf := Nat.minFac_prime (show m ≠ 1 by omega)
  right
  calc liouville m = liouville (m.minFac * s) := congrArg _ eq
       _ = 1 := by rw [liouville_apply_mul, prime_sign hf, prime_sign hs]; norm_num

/-- Count by number of negative signs. -/
theorem cubic_score (a b c d : ℤ)
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (hc : c = -1 ∨ c = 1) (hd : d = -1 ∨ d = 1) :
    4*(a*b+a*c+a*d+b*c+b*d+c*d) - 3*(a*b*c+a*b*d+a*c*d+b*c*d) - 3*(a+b+c+d) =
      if a+b+c+d = -4 then 48 else if a+b+c+d = 0 then -8 else 0 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num

private lemma detect (w x y z : ℕ) (hw : 1 < w) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (rw' : w < w.minFac ^ 3) (rx : x < x.minFac ^ 3)
    (ry : y < y.minFac ^ 3) (rz : z < z.minFac ^ 3)
    (pos : let a := liouville w
           let b := liouville x
           let c := liouville y
           let d := liouville z
           0 < 4*(a*b+a*c+a*d+b*c+b*d+c*d) - 3*(a*b*c+a*b*d+a*c*d+b*c*d) - 3*(a+b+c+d)) :
    w.Prime ∧ x.Prime ∧ y.Prime ∧ z.Prime := by
  have A := sign_cases hw rw'
  have B := sign_cases hx rx
  have C := sign_cases hy ry
  have D := sign_cases hz rz
  dsimp only at pos
  rw [cubic_score _ _ _ _ (A.imp_left And.left) (B.imp_left And.left)
    (C.imp_left And.left) (D.imp_left And.left)] at pos
  have h4 : liouville w + liouville x + liouville y + liouville z = -4 := by
    split_ifs at pos <;> omega
  have a := A.imp_left And.left
  have b := B.imp_left And.left
  have c := C.imp_left And.left
  have d := D.imp_left And.left
  exact ⟨(A.resolve_right (by omega)).2, (B.resolve_right (by omega)).2,
    (C.resolve_right (by omega)).2, (D.resolve_right (by omega)).2⟩

/-- A negative first moment on arbitrarily late sifted intervals. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    let W := (Icc X (2*X)).filter fun k =>
      30*k+11 < (30*k+11).minFac ^ 3 ∧ 30*k+13 < (30*k+13).minFac ^ 3 ∧
      30*k+17 < (30*k+17).minFac ^ 3 ∧ 30*k+19 < (30*k+19).minFac ^ 3
    (∑ k ∈ W, (liouville (30*k+11) + liouville (30*k+13) +
      liouville (30*k+17) + liouville (30*k+19))) < 0

/-- An eventual one-sided inequality comparing pairs and triples. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let W := (Icc X (2*X)).filter fun k =>
      30*k+11 < (30*k+11).minFac ^ 3 ∧ 30*k+13 < (30*k+13).minFac ^ 3 ∧
      30*k+17 < (30*k+17).minFac ^ 3 ∧ 30*k+19 < (30*k+19).minFac ^ 3
    0 ≤ ∑ k ∈ W,
      let a := liouville (30*k+11)
      let b := liouville (30*k+13)
      let c := liouville (30*k+17)
      let d := liouville (30*k+19)
      4*(a*b+a*c+a*d+b*c+b*d+c*d) - 3*(a*b*c+a*b*d+a*c*d+b*c*d)

theorem main : H1 → H2 → OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1.H2 := by
  rintro h1 ⟨B,h2⟩ N
  obtain ⟨X,hX,neg⟩ := h1 (max B N)
  have nonneg := h2 X (by omega)
  let W := (Icc X (2*X)).filter fun k =>
    30*k+11 < (30*k+11).minFac ^ 3 ∧ 30*k+13 < (30*k+13).minFac ^ 3 ∧
    30*k+17 < (30*k+17).minFac ^ 3 ∧ 30*k+19 < (30*k+19).minFac ^ 3
  let T (k : ℕ) := liouville (30*k+11) + liouville (30*k+13) +
      liouville (30*k+17) + liouville (30*k+19)
  let F (k : ℕ) :=
    let a := liouville (30*k+11)
    let b := liouville (30*k+13)
    let c := liouville (30*k+17)
    let d := liouville (30*k+19)
    4*(a*b+a*c+a*d+b*c+b*d+c*d) - 3*(a*b*c+a*b*d+a*c*d+b*c*d)
  change ∑ k ∈ W, T k < 0 at neg
  change 0 ≤ ∑ k ∈ W, F k at nonneg
  have pos : ∃ k ∈ W, 0 < F k - 3*T k := by
    by_contra! h
    have le : ∑ k ∈ W, (F k - 3*T k) ≤ 0 := sum_nonpos h
    rw [sum_sub_distrib, ← mul_sum] at le
    omega
  obtain ⟨k,hk,h⟩ := pos
  obtain ⟨mem,A,B',C,D⟩ := mem_filter.mp hk
  obtain ⟨h11,h13,h17,h19⟩ := detect _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    A B' C D h
  have lower := (mem_Icc.mp mem).1
  refine ⟨k,by omega,?_⟩
  intro q _ hq sq
  have lt : q < 30*k+11 := by
    by_contra! ge
    nlinarith
  exact ⟨fun d => by have := (Nat.dvd_prime h11).mp d; omega,
         fun d => by have := (Nat.dvd_prime h13).mp d; omega,
         fun d => by have := (Nat.dvd_prime h17).mp d; omega,
         fun d => by have := (Nat.dvd_prime h19).mp d; omega⟩

/-- Obstruction for any symmetric quadratic minorant A+B*T+C*Q.
At the first two moments of independent signs with prime probability p,
weights (1-2p)^2, 4p-6p^2 and 2p^2 on zero, one and three primes
give exactly the same expectation. In particular no positive lower bound
is possible from those moments alone in this range. -/
theorem quadratic_obstruction (A B C p : ℚ) (hp : 0 ≤ p) (hu : 3*p ≤ 2)
    (h0 : A + 4*B + 6*C ≤ 0) (h1 : A + 2*B ≤ 0) (h3 : A - 2*B ≤ 0) :
    A + 4*(1-2*p)*B + 6*(1-2*p)^2*C ≤ 0 := by
  have eq : A + 4*(1-2*p)*B + 6*(1-2*p)^2*C =
      (1-2*p)^2 * (A+4*B+6*C) + (2*p*(2-3*p)) * (A+2*B) + 2*p^2 * (A-2*B) := by
    ring
  rw [eq]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h0)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) h1))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h3)

/-- Unlike a quadratic, the score has strictly positive value at the
independent moments for every p above one half. This calculation is
algebraic and does not assert independence of arithmetic functions. -/
theorem cubic_at_independent_moments (p : ℚ) (hp : 1 < 2*p) :
    0 < 4*(6*(1-2*p)^2) - 3*(4*(1-2*p)^3) - 3*(4*(1-2*p)) := by
  have eq : 4*(6*(1-2*p)^2) - 3*(4*(1-2*p)^3) - 3*(4*(1-2*p)) =
      48 * p^2 * (2*p-1) := by ring
  rw [eq]
  have h : 0 < p := by linarith
  exact mul_pos (by positivity) (sub_pos.mpr hp)

end OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1_H2_R1
