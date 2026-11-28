import OMAStatements.S_oeis_a187607
import Mathlib

namespace OMA.A187607Proof
open OMA.S_oeis_a187607

private theorem starts_iff (n : ℕ) (d e t : ℤ) :
    t ∈ starts n d e ↔
      0 ≤ t ∧ t < n ∧ 0 ≤ t+d ∧ t+d < n ∧ 0 ≤ t+d+e ∧ t+d+e < n := by
  simp only [starts, Finset.mem_Icc, min_def, max_def]
  split_ifs <;> omega

private theorem count (n : ℕ) : a n = (3*(n-2)+(n-4))^2 := by
  have s11 : (starts n (-1) (-1)).card = n-2 := by
    rw [starts, Int.card_Icc]
    norm_num
    omega
  have s12 : (starts n (-1) 2).card = n-2 := by
    rw [starts, Int.card_Icc]
    norm_num
    omega
  have s21 : (starts n 2 (-1)).card = n-2 := by
    rw [starts, Int.card_Icc]
    norm_num
    omega
  have s22 : (starts n 2 2).card = n-4 := by
    rw [starts, Int.card_Icc]
    norm_num
    omega
  norm_num [a,moves,placements, Prod.ext_iff, s11,s12,s21,s22]
  ring

private theorem closed (n : ℕ) (hn : 3 < n) :
    (a n : ℚ) = 16*(n:ℚ)^2-80*n+100 := by
  rw [count]
  push_cast [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega)]
  ring

private theorem firstTerms :
    a 0=0 ∧ a 1=0 ∧ a 2=0 ∧ a 3=9 ∧ a 4=36 ∧ a 5=100 ∧ a 6=196 ∧ a 7=324 := by
  norm_num [count]

private theorem recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℚ) = 3*a (n-1)-3*a (n-2)+a (n-3) := by
  rw [closed _ (by omega),closed (n-1) (by omega),closed (n-2) (by omega),closed (n-3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

private theorem generating :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^3 = X^3 * (9+9*X+19*X^2-5*X^3)) := by
  open PowerSeries in
  let A : PowerSeries ℚ := mk (fun n => (a n : ℚ))
  let X : PowerSeries ℚ := PowerSeries.X
  have den : A*(1-X)^3 = A-(3 • A)*X^1+(3 • A)*X^2-A*X^3 := by
    simp only [nsmul_eq_mul]
    ring
  have num : X^3*(9+9*X+19*X^2-5*X^3) = PowerSeries.C (9:ℚ)*X^3+
      PowerSeries.C (9:ℚ)*X^4+PowerSeries.C (19:ℚ)*X^5-PowerSeries.C (5:ℚ)*X^6 := by
    norm_num [map_ofNat]
    ring
  change A*(1-X)^3 = _
  rw [den,num]
  ext n
  simp only [map_add, map_sub, X, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_C,
    map_nsmul, A, PowerSeries.coeff_mk]
  by_cases big : 6 < n
  · simp (disch := omega) only [if_neg,if_pos,nsmul_eq_mul]
    norm_num
    linarith [recurrence n big]
  · interval_cases n <;> norm_num [count]

end OMA.A187607Proof

open OMA.S_oeis_a187607 OMA.A187607Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a187607.main := by
  exact ⟨closed,generating,recurrence⟩
