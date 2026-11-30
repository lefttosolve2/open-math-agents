import A24Finite

namespace Erdos1052.Fifth73.Search

def powerFast (p start lo hi : Nat) (ok child : Nat → Bool) : Bool :=
  if 2 ≤ p ∧ hi < p^4 ∧ 2 ≤ start then
    !(decide (start ≤ 2) && decide (lo ≤ p^2) && decide (p^2 ≤ hi) && ok 2) || child 2
  else powerBranches p start lo hi ok child

theorem powerFast_eq {p start lo hi : Nat} (ok child : Nat → Bool) :
    powerFast p start lo hi ok child = powerBranches p start lo hi ok child := by
  unfold powerFast
  split_ifs with bounds
  · apply Bool.eq_iff_iff.mpr
    constructor
    · intro closed
      apply List.all_eq_true.mpr
      intro e _
      by_cases yes : e%2=0 ∧ start ≤ e ∧ lo ≤ p^e ∧ p^e ≤ hi ∧ ok e=true
      · have small : e<4 := by
          by_contra! ge
          exact (Nat.not_le_of_gt bounds.2.1) ((Nat.pow_le_pow_right (by omega) ge).trans yes.2.2.2.1)
        have eq : e=2 := by omega
        subst e
        simpa using closed
      · have bad : (e%2 == 0 && decide (start ≤ e) && decide (lo ≤ p^e) && decide (p^e ≤ hi) && ok e)=false := by
          apply Bool.eq_false_iff.mpr
          intro valid
          exact yes (by simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] using valid)
        simp only [bad,Bool.not_false,Bool.true_or]
    · intro closed
      by_cases yes : start ≤ 2 ∧ lo ≤ p^2 ∧ p^2 ≤ hi ∧ ok 2=true
      · by_cases childOk : child 2=true
        · simp [childOk]
        · have fail := powerBranches_preserve p 2 start lo hi ok child bounds.1 (by decide) yes.1
              yes.2.1 yes.2.2.1 yes.2.2.2 (by simpa using childOk)
          simp [fail] at closed
      · simp [Bool.not_eq_true',Bool.and_eq_true,and_assoc] at *
        grind
  · rfl
end Erdos1052.Fifth73.Search
