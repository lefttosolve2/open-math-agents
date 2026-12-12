import Lean.Elab.Tactic.Omega

namespace TernaryFractionalWindows

-- Endpoints and samples are scaled by a common positive denominator.
theorem one_step_nesting (left next sample scale : Int)
    (lower : 4*left ≤ 3*next) (upper : 3*next ≤ 4*left+scale)
    (member : next ≤ sample ∧ sample < next+scale) :
    4*left ≤ 3*sample ∧ 3*sample < 4*(left+scale) := by omega

theorem paired_step_nesting (left next sample scale : Int)
    (lower : 16*left ≤ 9*next) (upper : 9*next ≤ 16*left+7*scale)
    (member : next ≤ sample ∧ sample < next+scale) :
    16*left ≤ 9*sample ∧ 9*sample < 16*(left+scale) := by omega

-- For A = 201/100, the first two floors are 2 and 2. Both pass
-- the interval test, but the prescribed successor of 2 is 3.
theorem two_tests_do_not_force_the_step :
    (201 / 100 : Nat) = 2 ∧ (4*201 / (3*100) : Nat) = 2 ∧
    ¬(100 ≤ (201 % 300 : Nat) ∧ (201 % 300 : Nat) < 200) ∧
    ¬(300 ≤ (4*201 % 900 : Nat) ∧ (4*201 % 900 : Nat) < 600) ∧
    (4*2+2)/3 = 3 := by decide

#print axioms one_step_nesting
#print axioms paired_step_nesting
#print axioms two_tests_do_not_force_the_step

end TernaryFractionalWindows
