import OMAReductions.R_mo_151396_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A scalar recurrence for the Fermat-prime congruence
Credit: @ksepehr

Read a row as the coefficients in increasing degree. At column d only
d−2 through d+1 in the previous two rows matter. Thus the constant
coefficient in row N can be found using just d ≤ min(n, N−n) in row n.
The cases 17 and 257 are checked below, and indices 5 through 19 are
excluded by factors. What remains is one finite computation at 65537
and a separate uniform problem for larger Fermat primes.
-/

namespace OMA.R_mo_151396_R1_H2_R1

open Polynomial OMA.S_mo_151396

lemma coeff_step (n : ℕ) (P Q : ℤ[X]) (d : ℕ) :
    let j : ℤ[X] := (n+1 : ℕ)
    let t := (n : ℤ) + 1
    ((4*j+1)*(2*X+3)*Q - 12*(X+1)*(X+2)*derivative Q -
       2*j*(2*j-1)*(X^2+3*X+3)*P).coeff d =
      (4*t + 1) * (3*Q.coeff d + 2*(if d = 0 then 0 else Q.coeff (d-1))) -
      12 * (2*((d : ℤ)+1)*Q.coeff (d+1) + 3*d*Q.coeff d +
        ((d : ℤ)-1)*(if d = 0 then 0 else Q.coeff (d-1))) -
      2*t*(2*t-1)*(3*P.coeff d + 3*(if d = 0 then 0 else P.coeff (d-1)) +
        (if d < 2 then 0 else P.coeff (d-2))) := by
  cases d with
  | zero =>
    simp only [pow_two, mul_assoc, add_mul, sub_mul, one_mul, coeff_sub, coeff_add,
      coeff_natCast_mul, coeff_ofNat_mul, coeff_X_mul_zero, coeff_derivative]
    norm_num
    ring
  | succ d =>
    cases d <;>
      simp only [pow_two, mul_assoc, add_mul, sub_mul, one_mul, coeff_sub, coeff_add,
        coeff_natCast_mul, coeff_ofNat_mul, coeff_X_mul_zero, coeff_X_mul, coeff_derivative] <;>
      simp <;> ring

lemma first_row (d : ℕ) :
    (2*X+3 : ℤ[X]).coeff d = if d = 0 then 3 else if d = 1 then 2 else 0 := by
  rw [show (3 : ℤ[X]) = C 3 by norm_num, coeff_add, coeff_ofNat_mul, coeff_X, coeff_C]
  cases d <;> simp [eq_comm]

/- Normalize the column by cases before accessing earlier rows. This lets the
kernel share equal cells reached by different sequences of index shifts. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_values (f : ℕ → ℤ[X]) (h0 : f 0 = 1) (h1 : f 1 = 2*X+3)
    (hs : ∀ n : ℕ,
      let j : ℤ[X] := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) :
    ((eval 0 (f 6) : ℤ) : ZMod 17)^4 = ((2 : ZMod 17)^2)^4 ∧
    ((eval 0 (f 96) : ℤ) : ZMod 257)^4 = ((2 : ZMod 257)^3)^4 := by
  let step := fun (n : ℕ) (r : (ℕ → ℤ) × (ℕ → ℤ)) => (r.2, fun col =>
      let cell := fun (d : ℕ) =>
        let j := (n : ℤ) + 1
        let x := r.1
        let y := r.2
        (4*j + 1) * (3*y d + 2*(if d = 0 then 0 else y (d-1))) -
        12 * (2*((d : ℤ)+1)*y (d+1) + 3*d*y d + ((d : ℤ)-1)*(if d = 0 then 0 else y (d-1))) -
        2*j*(2*j-1)*(3*x d + 3*(if d = 0 then 0 else x (d-1)) + (if d < 2 then 0 else x (d-2)))
      Nat.casesOn (motive := fun _ => ℤ) col (cell 0) (fun d => cell (d+1)))
  let c := Nat.rec (motive := fun _ => (ℕ → ℤ) × (ℕ → ℤ))
    ((fun d => if d = 0 then 1 else 0), fun d => if d = 0 then 3 else if d = 1 then 2 else 0)
    step
  have correct (n : ℕ) : c n = ((f n).coeff, (f (n+1)).coeff) := by
    induction n with
    | zero =>
      rw [h0, h1]
      exact Prod.ext (funext fun d => (coeff_one (n := d)).symm)
        (funext fun d => (first_row d).symm)
    | succ n ih =>
      change step n (c n) = ((f (n+1)).coeff, (f (n+2)).coeff)
      rw [ih, hs n]
      refine Prod.ext rfl ?_
      funext d
      cases d with
      | zero => exact (coeff_step n (f n) (f (n+1)) 0).symm
      | succ d => exact (coeff_step n (f n) (f (n+1)) (d+1)).symm
  have checks : (c 6).1 0 % 17 = 16 ∧ (c 96).1 0 % 257 = 129 := by
    dsimp only [c, step]
    decide +kernel
  rw [correct 6, correct 96] at checks
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    ← ZMod.intCast_mod _ 17, ← ZMod.intCast_mod _ 257]
  rw [show (f 6).coeff 0 % (↑(17 : ℕ) : ℤ) = 16 from checks.1,
      show (f 96).coeff 0 % (↑(257 : ℕ) : ℤ) = 129 from checks.2]
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Fermat.fermat_number_are_composite.R1.H1.lean#L3-L11 (via LTS Wiki)
lemma composite (n : ℕ) (hlo : 4 < n) (hhi : n ≤ 19) : ¬ (fermatNumber n).Prime := by
  have k (q : ℕ) (h : 2 ≤ q ∧ q < 2 ^ 2 ^ n + 1 ∧ (2 ^ 2 ^ n + 1) % q = 0 := by decide +kernel) :
      ¬ (fermatNumber n).Prime :=
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h.2.2) h.1 h.2.1
  interval_cases n
  exacts [k 641, k 274177, k 59649589127497217, k 1238926361552897, k 2424833, k 45592577, k 319489,
    k 114689, k 2710954639361, k 116928085873074369829035993834596371340386703423373313,
    k 1214251009, k 825753601, k 31065037602817, k 13631489, k 70525124609]

/-- The coefficient calculation descends to every residue ring. -/
lemma rows_mod (p : ℕ) (f : ℕ → ℤ[X]) (h0 : f 0 = 1) (h1 : f 1 = 2*X+3)
    (hs : ∀ n : ℕ,
      let j : ℤ[X] := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) :
    let c := fun n d => ((f n).coeff d : ZMod p)
    (∀ d, c 0 d = if d = 0 then 1 else 0) ∧
    (∀ d, c 1 d = if d = 0 then 3 else if d = 1 then 2 else 0) ∧
    (∀ n d : ℕ,
      let j := (n : ZMod p) + 1
      let x := c n
      let y := c (n+1)
      c (n+2) d =
        (4*j + 1) * (3*y d + 2*(if d = 0 then 0 else y (d-1))) -
        12 * (2*((d : ZMod p)+1)*y (d+1) + 3*d*y d + ((d : ZMod p)-1)*(if d = 0 then 0 else y (d-1))) -
        2*j*(2*j-1)*(3*x d + 3*(if d = 0 then 0 else x (d-1)) + (if d < 2 then 0 else x (d-2)))) := by
  dsimp only
  refine ⟨fun d => ?_, fun d => ?_, fun n d => ?_⟩
  · rw [h0, coeff_one]
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]
  · rw [h1, first_row]
    simp only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero]
  · rw [hs n, coeff_step]
    simp only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_natCast,
      Int.cast_add, Int.cast_sub, Int.cast_mul]

/-- A finite calculation of the fourth power in the field of order 65537.
The expected entry at (24576, 0) is 16. -/
def H1 : Prop :=
  let p := 65537
  ∀ c : ℕ → ℕ → ZMod p,
    (∀ d, c 0 d = if d = 0 then 1 else 0) →
    (∀ d, c 1 d = if d = 0 then 3 else if d = 1 then 2 else 0) →
    (∀ n d : ℕ,
      let j := (n : ZMod p) + 1
      let x := c n
      let y := c (n+1)
      c (n+2) d =
        (4*j + 1) * (3*y d + 2*(if d = 0 then 0 else y (d-1))) -
        12 * (2*((d : ZMod p)+1)*y (d+1) + 3*d*y d + ((d : ZMod p)-1)*(if d = 0 then 0 else y (d-1))) -
        2*j*(2*j-1)*(3*x d + 3*(if d = 0 then 0 else x (d-1)) + (if d < 2 then 0 else x (d-2)))) →
    c 24576 0 ^ 4 = ((2 : ZMod p)^4)^4

/-- A uniform scalar congruence for all remaining possible Fermat primes. -/
def H2 : Prop :=
  ∀ k : ℕ, 20 ≤ k → (fermatNumber k).Prime →
    let p := fermatNumber k
    ∀ c : ℕ → ℕ → ZMod p,
    (∀ d, c 0 d = if d = 0 then 1 else 0) →
    (∀ d, c 1 d = if d = 0 then 3 else if d = 1 then 2 else 0) →
    (∀ n d : ℕ,
      let j := (n : ZMod p) + 1
      let x := c n
      let y := c (n+1)
      c (n+2) d =
        (4*j + 1) * (3*y d + 2*(if d = 0 then 0 else y (d-1))) -
        12 * (2*((d : ZMod p)+1)*y (d+1) + 3*d*y d + ((d : ZMod p)-1)*(if d = 0 then 0 else y (d-1))) -
        2*j*(2*j-1)*(3*x d + 3*(if d = 0 then 0 else x (d-1)) + (if d < 2 then 0 else x (d-2)))) →
    c (3*(p-1)/8) 0 ^ 4 = ((2 : ZMod p)^k)^4

theorem main : H1 → H2 → OMA.R_mo_151396_R1.H2 := by
  intro finiteCase uniformCase
  let f := Nat.twoStepInduction (motive := fun _ => ℤ[X]) 1 (2*X+3)
    (fun n P Q =>
      let j : ℤ[X] := (n+1 : ℕ)
      (4*j+1)*(2*X+3)*Q - 12*(X+1)*(X+2)*derivative Q -
        2*j*(2*j-1)*(X^2+3*X+3)*P)
  have hs (n : ℕ) :
      let j : ℤ[X] := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n := by
    exact Nat.twoStepInduction.eq_3 _ _ _ n
  refine ⟨f, rfl, rfl, hs, ?_⟩
  intro k hk hp
  by_cases h : k < 4
  · have small := small_values f rfl rfl hs
    rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
    · exact small.1
    · exact small.2
  dsimp only
  rw [← coeff_zero_eq_eval_zero]
  obtain ⟨r0,r1,rs⟩ := rows_mod (fermatNumber k) f rfl rfl hs
  by_cases e : k = 4
  · subst k
    exact finiteCase (fun n d => ((f n).coeff d : ZMod 65537)) r0 r1 rs
  have large : 20 ≤ k := by
    by_contra hn
    exact composite k (by omega) (by omega) hp
  exact uniformCase k large hp (fun n d => ((f n).coeff d : ZMod (fermatNumber k))) r0 r1 rs

end OMA.R_mo_151396_R1_H2_R1
