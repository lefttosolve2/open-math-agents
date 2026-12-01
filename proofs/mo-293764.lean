import OMAStatements.S_mo_293764
import Mathlib

namespace OMA.P293764

open ArithmeticFunction OMA.S_mo_293764

def sg (k n : ℕ) : ℕ := ∑ d ∈ n.divisors, d ^ k

def cv (k l n : ℕ) : ℤ := ∑ m ∈ Finset.Ico 1 n, ((sg k m : ℕ) : ℤ) * ((sg l (n - m) : ℕ) : ℤ)

def chk (n : ℕ) : Bool :=
  decide (12 * cv 1 1 n = 5 * ((sg 3 n : ℕ) : ℤ) + (1 - 6 * (n : ℤ)) * ((sg 1 n : ℕ) : ℤ)) &&
  decide (240 * cv 1 3 n = 21 * ((sg 5 n : ℕ) : ℤ) - 10 * (3 * (n : ℤ) - 1) * ((sg 3 n : ℕ) : ℤ)
      - ((sg 1 n : ℕ) : ℤ))

lemma allchk : (List.range 61).all (fun n => decide (n < 1) || chk n) = true := by
  decide +kernel

lemma sg_eq (k n : ℕ) : ArithmeticFunction.sigma k n = sg k n := by
  simp [sg, ArithmeticFunction.sigma_apply]

lemma conv_eq (k l n : ℕ) : conv k l n = cv k l n := by
  simp [conv, cv, sg_eq]

end OMA.P293764

theorem OMA.solution : type_of% @OMA.S_mo_293764.main := by
  intro n hn
  have h1 := Finset.mem_Icc.mp hn
  have h := List.all_eq_true.mp OMA.P293764.allchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · simp only [OMA.P293764.chk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [OMA.S_mo_293764.conv, OMA.P293764.sg_eq]
    exact h
