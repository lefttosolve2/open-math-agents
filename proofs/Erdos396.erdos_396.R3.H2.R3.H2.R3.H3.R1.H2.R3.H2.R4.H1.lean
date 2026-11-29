import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4

namespace WindowCredit
open Nat Finset

theorem short {p i : ℕ} (pr : p.Prime) (hi : i<p) :
    padicValNat p (centralBinom i) = if p≤2*i then 1 else 0 := by
  let : Fact p.Prime := ⟨pr⟩
  have fact {r : ℕ} (h : r<p) : padicValNat p r.factorial=0 := by
    simpa using WindowBlocks.factorial_digit p 0 r h
  have bal:=WindowBlocks.binomial_balance p i
  rw [fact hi] at bal
  split
  · rename_i h
    have z := WindowBlocks.factorial_digit p 1 (2*i-p) (by omega)
    rw [mul_one,show p+(2*i-p)=2*i by omega] at z
    simp at z
    omega
  · rename_i h
    rw [fact (by omega)] at bal
    omega

/-- Once the low offset i is known to lie in the first p digits, it contributes
one valuation precisely in its upper half. At a full-block boundary, the
extra correction is needed for the exact valuation but cannot affect the test. -/
theorem price {p e u i : ℕ} (pr : p.Prime) (ep : 0<e) (ip : i<p) :
    e ≤ padicValNat p (centralBinom (p^e*u+i)) ↔
    e ≤ padicValNat p (centralBinom u)+(if p≤2*i then 1 else 0) := by
  let : Fact p.Prime := ⟨pr⟩
  have pP : p≤p^e := by simpa using Nat.pow_le_pow_right pr.pos ep
  by_cases no : 2*i<p^e
  · rw [WindowBlocks.no_boundary no,short pr ip]
  · have ge := Nat.le_of_not_gt no
    have eq1 : e=1 := by
      by_contra hn
      have step := Nat.pow_le_pow_right pr.pos (by omega : 2≤e)
      rw [pow_two] at step
      have low := Nat.mul_le_mul_right p pr.two_le
      omega
    rw [WindowBlocks.boundary (ip.trans_le pP) ge,short pr ip,if_pos (by omega : p≤2*i),eq1]
    omega

theorem sole {p k i e u : ℕ} (pr : p.Prime) (kp : k<p) (ik : i≤k)
    (ep : 0<e) (up : 0<u) (cop : ¬p∣u) :
    ((p^e*u+i).descFactorial (k+1)).factorization p=e := by
  have pP : p≤p^e := by simpa using Nat.pow_le_pow_right pr.pos ep
  rw [WindowDemand.local_demand pr up (by omega) (by omega)]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp [padicValNat.eq_zero_of_not_dvd cop]
  · intro j jm ji
    have jk : j≤k := by have := mem_range.mp jm;omega
    have size : i-j+(j-i)<p := by omega
    rw [if_neg ji,←Nat.factorization_def _ pr,Nat.factorization_eq_zero_of_lt size]

theorem test {p k i e u : ℕ} (pr : p.Prime) (kp : k<p) (ik : i≤k)
    (ep : 0<e) (up : 0<u) (cop : ¬p∣u) :
    ((p^e*u+i).descFactorial (k+1)).factorization p ≤ (centralBinom (p^e*u+i)).factorization p ↔
    e ≤ padicValNat p (centralBinom u)+(if p≤2*i then 1 else 0) := by
  rw [sole pr kp ik ep up cop,Nat.factorization_def _ pr,price pr ep (ik.trans_lt kp)]

end WindowCredit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R4.H1 := by
  intro p k i e u pp kp ik ep up cop
  exact WindowCredit.test pp kp ik ep up cop
