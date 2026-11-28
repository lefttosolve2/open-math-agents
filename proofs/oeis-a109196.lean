import OMAStatements.S_oeis_a109196

namespace OMA.P109196

open OMA.S_oeis_a109196

private theorem controls :
    [a 2,a 3,a 4,a 5,a 6,a 7,a 8] = [1,3,11,35,112,350,1087] ∧
    [b025565 1,b025565 2,b025565 3,b025565 4,b025565 5] = [1,2,4,10,26] ∧
    [b103872 0,b103872 1,b103872 2,b103872 3,b103872 4] = [0,2,2,6,12] := by decide

private theorem values : A 2 = 2/3 ∧ B 2 = 1/2 ∧ AB 2 = 0 ∧ hyperC 2 = 4/3 := by
  norm_num [A,B,AB,gauss,hyperC,poch,oddProduct,Nat.factorial,Finset.sum_range_succ]

private theorem other_clauses_at_two :
    (a 2:ℚ) = (2*(-1:ℚ)^2 + 2*3^2 + AB 2 - 3*(2+1:ℚ)*hyperC 2)/8 ∧
      AB 2 = (b103872 (2-2) : ℚ) := by
  norm_num [values.2.2.1,values.2.2.2,a,b103872,central,walks]

private theorem shifted_values :
    hyperC 2 = (b025565 3:ℚ)/3 ∧ hyperC 3 = (b025565 4:ℚ)/4 ∧
    hyperC 4 = (b025565 5:ℚ)/5 := by
  norm_num [hyperC,poch,Nat.factorial,Finset.sum_range_succ,b025565,central,walks]

private theorem no_integer_numerator (m : ℤ) : (4:ℚ)/3 ≠ (m:ℚ)/2 := by
  intro h
  have hq : (3:ℚ)*(m:ℚ)=8 := by linarith
  have hi : 3*m=8 := by exact_mod_cast hq
  omega

theorem disproof : ¬ (type_of% @OMA.S_oeis_a109196.main) := by
  intro h
  have hc := (h 2 (by decide)).2.2
  have hv := values.2.2.2
  rw [hv] at hc
  apply no_integer_numerator (b025565 2 : ℤ)
  simpa only [Int.cast_natCast,Nat.cast_ofNat] using hc

end OMA.P109196

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a109196.main) := OMA.P109196.disproof
