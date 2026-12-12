import OMAReductions.R_OeisA236998_conjecture_3_R1
import Mathlib.Tactic.FinCases

-- Credit: @3tea-1heart. Shorter proof of the finite step first proved by @JamesSlash.
-- A greedy cover gives 31 shared candidates. Check six blocks of 67 inputs.
private def phi (m : ℕ) :=
  (m / ∏ p ∈ m.primeFactors, p) * ∏ p ∈ m.primeFactors, (p - 1)

private def test (n : ℕ) : Prop :=
  1 < n → n ≠ 4 → n ≠ 7 → n ≠ 60 → n ≠ 199 → n ≠ 267 →
    [2,32,18,4,8,25,6,54,98,121,24,9,1,3,16,75,12,200,242,50,100,36,5,60,48,108,49,40,99,7,96].any
      (fun k => decide (0 < k ∧ k < n ∧ IsSquare (k * phi (n - k)))) = true

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA236998_conjecture_3_R1.H1 := by
  have cover (i : Fin 6) : ∀ j ∈ List.range 67, test (67*i.val+j) := by
    unfold test
    fin_cases i <;> decide +kernel
  intro n hn h4 h7 h60 h199 h267 hle
  let i : Fin 6 := ⟨n/67, by omega⟩
  have h := cover i (n%67) (List.mem_range.mpr (by omega))
  rw [show 67*i.val+n%67 = n from Nat.div_add_mod n 67] at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp (h hn h4 h7 h60 h199 h267)
  refine ⟨k, ?_⟩
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact of_decide_eq_true hk
