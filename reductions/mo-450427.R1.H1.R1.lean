import OMAReductions.R_mo_450427_R1

open OMA.S_mo_450427

-- Reduction mo-450427.R1.H1.R1 of step mo-450427.R1.H1
-- Credit: @tygyh

namespace OMA.R_mo_450427_R1_H1_R1

def H1 : Prop :=
  ∀ n a b : ℕ, 7 ≤ n → Odd n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    a < b → Odd a → Odd b → (a = 1 ∨ b = n) → HasPrimeSumPath n a b

def H2 : Prop :=
  ∀ n a b : ℕ, 7 ≤ n → Odd n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
    a < b → Odd a → Odd b → 1 < a → b < n → HasPrimeSumPath n a b

theorem main : H1 → H2 → OMA.R_mo_450427_R1.H1 := by
  intro hBoundary hInterior n a b hn ho ha hb hab hoddA hoddB
  by_cases hboundary : a = 1 ∨ b = n
  · exact hBoundary n a b hn ho ha hb hab hoddA hoddB hboundary
  · have haLower : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hbUpper : b ≤ n := (Finset.mem_Icc.mp hb).2
    have haInterior : 1 < a := by omega
    have hbInterior : b < n := by omega
    exact hInterior n a b hn ho ha hb hab hoddA hoddB haInterior hbInterior

end OMA.R_mo_450427_R1_H1_R1
