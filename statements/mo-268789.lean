import Mathlib

/-!
# A finite labelled-neighborly count from Gil Kalai's question

Source: Gil Kalai, MathOverflow question 268789 (May 2017),
https://mathoverflow.net/questions/268789 (CC BY-SA 3.0), source SHA256
5b765f5ecd08a357a856a327b8c434f732563380dc30b38da4da38d4c34888ff.
The question asks for formulas counting labelled d-polytopes with d+3
vertices.  The displayed answer states that for neighborly polytopes with
even d and n=d+3, the count is (n-1)!/2.  This is its d=2, n=5 instance.
-/
namespace OMA.S_mo_268789

theorem main : Nat.factorial (5 - 1) / 2 = 12 := by
  sorry

end OMA.S_mo_268789
