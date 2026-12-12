import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1
import Mathlib

-- Credit: @HrBDev
-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R3
-- Count small parity multipliers instead of requiring a contracting prefix.
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R3
open Finset CollatzConjecture

/-- Along an injective shortcut orbit, multipliers below 32^m occur O(29^m) times. -/
def H1 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  ∀ n : ℕ, 0 < n → Function.Injective (fun i : ℕ => T^[i] n) →
    ∃ C : ℕ, ∀ m N : ℕ,
      ((range N).filter (fun k =>
        3^((range k).filter (fun i => T^[i] n % 2 = 1)).card < 32^m * 2^k)).card ≤ C * 29^m

/-- Excess visits to the low multiplier region on a noncontracting word.
The allowed multiplier grows with m, and the indices need not be consecutive. -/
def H2 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  ∀ n : ℕ, 10000 ≤ n →
    (n % 128 = 27 ∨ n % 128 = 31 ∨ n % 128 = 39 ∨ n % 128 = 47 ∨
     n % 128 = 63 ∨ n % 128 = 71 ∨ n % 128 = 79 ∨ n % 128 = 91 ∨
     n % 128 = 95 ∨ n % 128 = 103 ∨ n % 128 = 111 ∨ n % 128 = 123 ∨ n % 128 = 127) →
    (∀ t : ℕ, n ≤ collatzStep^[t] n) →
    (∀ t : ℕ, 2^((range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card ≤
      3^((range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card) →
    ∀ C : ℕ, ∃ m N : ℕ, C * 29^m <
      ((range N).filter (fun k =>
        3^((range k).filter (fun i => T^[i] n % 2 = 1)).card < 32^m * 2^k)).card

private lemma distinct (n : ℕ) (escape : ∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) :
    Function.Injective (fun i : ℕ => collatzStep^[i] n) := by
  suffices sep : ∀ i j : ℕ, i < j → collatzStep^[i] n ≠ collatzStep^[j] n by
    intro i j h
    exact le_antisymm (le_of_not_gt (fun hlt => sep j i hlt h.symm))
      (le_of_not_gt (fun hlt => sep i j hlt h))
  intro i j hlt he
  have cyc : Function.IsPeriodicPt collatzStep (j-i) (collatzStep^[i] n) := by
    change collatzStep^[j-i] (collatzStep^[i] n) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, he]
  let f := fun l => collatzStep^[l] n
  obtain ⟨t, ht⟩ := escape ((range j).sup f)
  apply ht.not_ge
  by_cases h : t < i
  · exact le_sup (f := f) (mem_range.mpr (by omega))
  rw [← Nat.add_sub_of_le (le_of_not_gt h), add_comm i, Function.iterate_add_apply,
      ← cyc.iterate_mod_apply (t-i), ← Function.iterate_add_apply]
  have := Nat.mod_lt (t-i) (show 0 < j-i by omega)
  exact le_sup (f := f) (mem_range.mpr (by omega))

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1.H1 := by
  intro bound many n hn hr low escape
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  let clock := fun j : ℕ => ∑ i ∈ range j, if T^[i] n % 2 = 0 then 1 else 2
  have inc : StrictMono clock := by
    apply strictMono_nat_of_lt_succ
    intro j
    unfold clock
    rw [sum_range_succ]
    split <;> omega
  have trace (j : ℕ) : T^[j] n = collatzStep^[clock j] n := by
    induction j with
    | zero => simp [clock]
    | succ j ih =>
      have step : clock (j+1) = clock j + (if T^[j] n % 2 = 0 then 1 else 2) :=
        sum_range_succ _ _
      rw [step, Function.iterate_succ_apply', ih]
      generalize hx : collatzStep^[clock j] n = x
      by_cases ev : Even x
      · rw [if_pos (Nat.even_iff.mp ev), Function.iterate_succ_apply', hx, collatzStep, if_pos ev]
        exact if_pos (Nat.even_iff.mp ev)
      · have ev' : Even (3*x+1) := by rw [Nat.even_iff] at ev ⊢; omega
        rw [if_neg (mt Nat.even_iff.mpr ev), Function.iterate_succ_apply',
          Function.iterate_succ_apply', hx, show collatzStep x = 3*x+1 by
            rw [collatzStep, if_neg ev], collatzStep, if_pos ev']
        exact if_neg (mt Nat.even_iff.mpr ev)
  have inj : Function.Injective (fun j : ℕ => T^[j] n) := by
    intro i j he
    exact inc.injective (distinct n escape ((trace i).symm.trans (he.trans (trace j))))
  by_contra! h
  obtain ⟨C, hC⟩ := bound n (by omega) inj
  obtain ⟨m, N, he⟩ := many n hn hr low h C
  exact he.not_ge (hC m N)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R3
