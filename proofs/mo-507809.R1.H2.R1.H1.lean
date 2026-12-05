import OMAReductions.R_mo_507809_R1_H2_R1

-- Step mo-507809.R1.H2.R1.H1: hypothesis H1 of reduction mo-507809.R1.H2.R1
-- Credit: @xiehaifeng717-ui
-- H1 := let T := fun u : ℕ => if u%3=0 then 4*(u/3) else 2*(u/3)+u%3/2   ∀ k b : ℕ, 3^k * (∑ i ∈ range (3^k), T^[k] (b+i)) ≤ (b+3^k)*8^k

theorem OMA.solution : OMA.R_mo_507809_R1_H2_R1.H1 :=
  OMA.R_mo_507809_R1_H2_R1.mean_budget

