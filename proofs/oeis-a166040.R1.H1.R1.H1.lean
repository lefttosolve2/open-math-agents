import OMAReductions.R_oeis_a166040_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace A166040TernaryPowers

open OMA.S_oeis_a166040
open Finset

private theorem ternary_symbol (k i : ℕ) :
    jacobiSym (i : ℤ) (3*9^k) = if i%3=0 then 0 else if i%3=1 then 1 else -1 := by
  have hpow : 3*9^k = (3:ℕ)^(2*k+1) := by
    rw [pow_succ,pow_mul]
    norm_num [mul_comm]
  have h0 : jacobiSym (0 : ℤ) 3=0 := jacobiSym.zero_left (by decide)
  have h1 : jacobiSym (1 : ℤ) 3=1 := jacobiSym.one_left _
  have h2 : jacobiSym (2 : ℤ) 3=-1 := by
    rw [show jacobiSym (2 : ℤ) 3 = jacobiSym (-1 : ℤ) 3 from
      jacobiSym.mod_left' (by decide)]
    rw [jacobiSym.neg _ (by decide : Odd 3), ZMod.χ₄_nat_three_mod_four (by decide : 3%4=3)]
    simp
  have hneg : (-1 : ℤ)^(2*k+1)=-1 := (odd_two_mul_add_one k).neg_one_pow
  rw [hpow,jacobiSym.pow_right,jacobiSym.mod_left (i : ℤ) 3,← Int.natCast_mod]
  have cases : i%3=0 ∨ i%3=1 ∨ i%3=2 := by omega
  rcases cases with h | h | h
  · simp [h,h0,zero_pow (by omega : 2*k+1 ≠ 0)]
  · simp [h,h1]
  · simp [h,h2,hneg]

private theorem partial_sum (k u : ℕ) :
    (∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) (3*9^k)) =
      if u%3=1 then 1 else 0 := by
  have shape : Icc 1 u = (range u).image (fun i => i+1) := by
    ext t
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨t-1,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [shape,sum_image (fun i _ j _ e => by omega)]
  clear shape
  induction u with
  | zero => simp
  | succ u ih =>
      rw [sum_range_succ,ih,ternary_symbol]
      have cases : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
      rcases cases with h | h | h
      · have next : (u+1)%3=1 := by omega
        simp [h,next]
      · have next : (u+1)%3=2 := by omega
        simp [h,next]
      · have next : (u+1)%3=0 := by omega
        simp [h,next]

private theorem count_blocks (m : ℕ) :
    (∑ u ∈ range (3*m), if u%3=1 then (0 : ℕ) else 1) = 2*m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 3*(m+1)=3*m+1+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih]
      have h0 : (3*m)%3=0 := by omega
      have h1 : (3*m+1)%3=1 := by omega
      have h2 : (3*m+1+1)%3=2 := by omega
      simp [h0,h1,h2]
      omega

theorem result (k : ℕ) : a (3*9^k/2)+1=2*9^k := by
  let n := 3*9^k/2
  have hodd : (9:ℕ)^k%2=1 := by rw [Nat.pow_mod]; norm_num
  have hq : 2*n+1=3*9^k := by dsimp [n]; omega
  have shape : range (2*n+1) = insert 0 (Icc 1 (2*n)) := by
    ext u
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have hcount :
      (∑ u ∈ range (2*n+1), if u%3=1 then (0 : ℕ) else 1) = a n+1 := by
    rw [shape,sum_insert (by simp)]
    unfold a
    rw [card_filter]
    simp only [hq,partial_sum]
    have he : ∀ u : ℕ, (if (if u%3=1 then (1:ℤ) else 0)=0 then (1:ℕ) else 0) =
        if u%3=1 then 0 else 1 := by
      intro u
      by_cases h : u%3=1 <;> simp [h]
    simp only [he]
    norm_num
    omega
  rw [hq] at hcount
  exact hcount.symm.trans (count_blocks (9^k))

end A166040TernaryPowers

theorem OMA.solution : OMA.R_oeis_a166040_R1_H1_R1.H1 :=
  A166040TernaryPowers.result
