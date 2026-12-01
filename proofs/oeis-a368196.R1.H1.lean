import OMAReductions.R_oeis_a368196_R1
import Mathlib

namespace OMA.R_oeis_a368196_R1

open OMA.S_oeis_a368196

/-- Test divisors in `[d, d + fuel)`, stopping when their squares exceed `n`. -/
private def trialDivision (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else if d ∣ n then false
    else trialDivision n fuel (d + 1)

private theorem trialDivision_spec (n fuel d : ℕ) :
    trialDivision n fuel d = true ↔
      ∀ m, d ≤ m → m < d + fuel → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [trialDivision, Nat.add_zero, true_iff]
    intro m hm hlt
    exact (not_lt_of_ge hm hlt).elim
  | succ fuel ih =>
    rw [trialDivision]
    split_ifs with hsq hd
    · refine ⟨fun _ m hm _ hmn => ?_, fun _ => rfl⟩
      exact (not_le_of_gt hsq ((Nat.mul_le_mul hm hm).trans hmn)).elim
    · simp only [false_iff]
      intro h
      exact h d le_rfl (by omega) (by omega) hd
    · rw [ih]
      constructor
      · intro h m hm hmf hmn
        rcases eq_or_lt_of_le hm with rfl | hdm
        · exact hd
        · exact h m hdm (by omega) hmn
      · intro h m hm hmf hmn
        exact h m (by omega) (by omega) hmn

private def isPrime (n : ℕ) : Bool :=
  if n < 2 then false else trialDivision n n 2

private theorem isPrime_spec (n : ℕ) : isPrime n = true ↔ n.Prime := by
  rw [isPrime, Nat.prime_def_le_sqrt]
  split_ifs with h
  · simp [Nat.not_le_of_lt h]
  · rw [trialDivision_spec]
    refine ⟨fun H => ⟨by omega, ?_⟩, fun H m hm _ hmn => H.2 m hm (Nat.le_sqrt.mpr hmn)⟩
    intro m hm hmn
    exact H m hm (by have := hmn.trans (Nat.sqrt_le_self n); omega) (Nat.le_sqrt.mp hmn)

/-- Search below `n` in descending order for a prime, with value zero if none exists. -/
private def previousPrime : ℕ → ℕ
  | 0 => 0
  | n + 1 => if isPrime n then n else previousPrime n

private theorem previousPrime_eq (n : ℕ) : previousPrime n = prevPrime n := by
  induction n with
  | zero =>
    have h : {p : ℕ | p.Prime ∧ p < 0} = ∅ := by ext; simp
    rw [previousPrime, prevPrime, h, csSup_empty]
    rfl
  | succ n ih =>
    simp only [previousPrime, isPrime_spec]
    by_cases hn : n.Prime
    · rw [if_pos hn, prevPrime]
      have hmax : IsGreatest {p : ℕ | p.Prime ∧ p < n + 1} n :=
        ⟨⟨hn, Nat.lt_succ_self n⟩, fun _ hp => Nat.lt_succ_iff.mp hp.2⟩
      exact hmax.csSup_eq.symm
    · have hset : {p : ℕ | p.Prime ∧ p < n + 1} = {p : ℕ | p.Prime ∧ p < n} := by
        ext p
        simp only [Set.mem_ofPred_eq, Nat.lt_succ_iff]
        refine and_congr_right fun hp => ⟨fun h => ?_, Nat.le_of_lt⟩
        exact lt_of_le_of_ne h (fun he => hn (he ▸ hp))
      rw [if_neg hn, ih, prevPrime, prevPrime, hset]

private def countPrimesBelow : ℕ → ℕ
  | 0 => 0
  | n + 1 => countPrimesBelow n + if isPrime n then 1 else 0

private theorem countPrimesBelow_eq (n : ℕ) : countPrimesBelow n = Nat.primeCounting' n := by
  induction n with
  | zero => simp [countPrimesBelow, Nat.primeCounting']
  | succ n ih =>
    rw [countPrimesBelow, ih, Nat.primeCounting', Nat.count_succ]
    simp only [isPrime_spec]

private def step (n : ℕ) : ℕ :=
  if n = 2 then 2
  else if isPrime n then n - previousPrime n
  else n + countPrimesBelow (n + 1)

private theorem step_eq : step = f := by
  funext n
  simp only [step, f, isPrime_spec, previousPrime_eq, countPrimesBelow_eq,
    Nat.primeCounting_eq_primeCounting'_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Every start in `[4, 100]` is at the fixed point `2` after thirty steps.
The finite orbit check follows the method of `CollatzConjecture.collatz_conjecture.R1.H2.R1.H1`. -/
private theorem allReachTwo : (List.range' 4 97).all (fun n => step^[30] n == 2) = true := by
  decide +kernel

end OMA.R_oeis_a368196_R1

open OMA.R_oeis_a368196_R1 in
theorem OMA.solution : OMA.R_oeis_a368196_R1.H1 := by
  intro n hn h₄
  have hmem : n ∈ List.range' 4 97 := List.mem_range'_1.mpr ⟨h₄, by omega⟩
  have h := List.all_eq_true.mp allReachTwo n hmem
  exact ⟨30, step_eq ▸ (beq_iff_eq.mp h)⟩
