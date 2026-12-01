import OMAStatements.S_mo_351457
open OMA.S_mo_351457
namespace Calc351
private def sm (p : Nat) : Nat → Nat := Nat.rec 0 (fun n v => v + p % (n+1))
private theorem sm_eq (p n : Nat) : sm p n = ∑ k ∈ Finset.Icc 1 n, p % k := by
  induction n with
  | zero => simp [sm]
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]; exact congrArg (· + p % (n+1)) ih
private def test (p : Nat) : Bool := (decide (2 ≤ p ∧ p.minFac = p) && decide (1 < Nat.gcd p (sm p p))) == (p == 2 || p == 11 || p == 17 || p == 2161)
private def allok : Nat → Bool := Nat.rec (test 0) (fun n v => v && test (n+1))
private theorem getok {p n : Nat} (h : allok n = true) (hp : p ≤ n) : test p = true := by
  induction n with
  | zero =>
    obtain rfl : p = 0 := by omega
    exact h
  | succ n ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : p = n+1
    · simpa [e] using hb
    · exact ih ha (by omega)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert : allok 2161 = true := by decide +kernel
private theorem test_spec (p : Nat) (h : test p = true) :
    (p.Prime ∧ 1 < p.gcd (S p)) ↔ p ∈ ({2,11,17,2161} : Finset ℕ) := by
  have he : (decide (2 ≤ p ∧ p.minFac = p) && decide (1 < p.gcd (sm p p))) =
      (p == 2 || p == 11 || p == 17 || p == 2161) := by simpa only [test, beq_iff_eq] using h
  have hi := Bool.eq_iff_iff.mp he
  simpa [S, sm_eq, or_assoc, Nat.prime_def_minFac] using hi
end Calc351
open Calc351
theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  exact test_spec p (getok cert hp)
