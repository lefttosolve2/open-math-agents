import OMAReductions.R_three_consecutive_integral_fibonacci_means_R1

/-!
# Eight progressions modulo 120

Track (S_m, F_{m+1}) modulo 120, where S_m is the sum of the first
m positive-index Fibonacci numbers. The step is (x,y) ↦ (x+y,x+1).
The state returns to (0,1) after 120 steps, so testing the full
gcd condition on a triple needs only 120 starting states.
-/

open Nat Finset

namespace FibScreen

private def run : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | i+1 =>
    let p := run i
    ((p.1+p.2)%120,(p.1+1)%120)

private def S (m : ℕ) := ∑ j ∈ Icc 1 m, fib j

private lemma sum_plus (m : ℕ) : S m + 1 = fib (m+2) := by
  have h : range (m+1) = insert 0 (Icc 1 m) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  unfold S
  rw [fib_succ_eq_succ_sum (m+1),h,sum_insert (by simp),fib_zero,zero_add]

private lemma run_eq (m : ℕ) : run m = (S m % 120, fib (m+1) % 120) := by
  induction m with
  | zero => simp [run,S]
  | succ m ih =>
    have add : S (m+1) = S m + fib (m+1) := by
      have h := sum_plus (m+1)
      rw [fib_add_two (n:=m+1)] at h
      change S (m+1) + 1 = fib (m+1) + fib (m+2) at h
      have t := sum_plus m
      omega
    rw [run,ih]
    dsimp only
    congr 1
    · rw [add,← Nat.add_mod]
    · change (S m % 120 + 1) % 120 = fib (m+2) % 120
      rw [← sum_plus, Nat.add_mod (S m) 1]

private lemma period (m : ℕ) : run (m+120) = run m := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [show m+1+120 = m+120+1 by omega, run, ih]
    rfl

private lemma residue (n : ℕ) : run (n%120) = run n := by
  have many (q : ℕ) : run (n%120 + 120*q) = run (n%120) := by
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add,mul_one,← add_assoc,period,ih]
  simpa only [Nat.mod_add_div] using (many (n/120)).symm

private def ok (m : ℕ) : Prop := Nat.gcd (m%120) 120 ∣ (run (m%120)).1

private instance (m : ℕ) : Decidable (ok m) := by
  unfold ok
  infer_instance

private lemma check (m : ℕ) : Nat.gcd m 120 ∣ S m ↔ ok m := by
  have g : Nat.gcd (m%120) 120 = Nat.gcd m 120 := by
    rw [Nat.gcd_comm m 120, Nat.gcd_rec 120 m]
  unfold ok
  rw [g,residue,run_eq]
  change Nat.gcd m 120 ∣ S m ↔ Nat.gcd m 120 ∣ S m % 120
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m 120)]

set_option maxRecDepth 4096 in
private lemma test : ∀ x : Fin 120, (∀ i : Fin 3, ok (x.val+i.val)) ↔
    x.val ∈ ({0,37,47,61,71,72,96,119} : Finset ℕ) := by decide +kernel

theorem reduce : OMA.R_three_consecutive_integral_fibonacci_means_R1.H2 := by
  intro n
  have h := test ⟨n%120,Nat.mod_lt _ (by decide)⟩
  refine Iff.trans ?_ h
  apply forall_congr'
  intro i
  change Nat.gcd (n+i.val) 120 ∣ S (n+i.val) ↔ ok (n%120+i.val)
  rw [check]
  unfold ok
  rw [Nat.mod_add_mod]

end FibScreen

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R1.H2 :=
  FibScreen.reduce
