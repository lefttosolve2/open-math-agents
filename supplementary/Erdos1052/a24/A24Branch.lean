import Std

/-! The finite branching operations used by the exponent search. -/
namespace Erdos1052.Fifth73.Search

theorem distinctBases_nodup (ps : List Nat) : ps.eraseDups.Nodup := by
  cases ps with
  | nil => simp
  | cons p ps =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],distinctBases_nodup _⟩
termination_by ps.length
decreasing_by
  have := List.length_filter_le (fun b : Nat => !(b == p)) ps
  simp_all <;> omega

/-- Split at a small prime: test its two small even exponents, then keep the
possibility that the base is absent or its exponent is at least six. -/
def smallBranches (start : Nat) (ok visitExact : Nat → Bool) (visitOther : Bool) : Bool :=
  [2,4].all (fun e => !(decide (start ≤ e) && ok e) || visitExact e) && visitOther

theorem smallBranches_preserve (start e : Nat) (ok visitExact : Nat → Bool) (other : Bool)
    (even : e % 2 = 0) (lower : 2 ≤ e) (floor : start ≤ e) (accept : ok e = true)
    (exactChild : e = 2 ∨ e = 4 → visitExact e = false)
    (otherChild : max start 6 ≤ e → other = false) :
    smallBranches start ok visitExact other = false := by
  by_cases small : e = 2 ∨ e = 4
  · have child := exactChild small
    rcases small with rfl | rfl <;> simp [smallBranches,floor,accept,child]
  · have big : max start 6 ≤ e := by omega
    simp [smallBranches,otherChild big]

theorem smallBranches_absent (start : Nat) (ok exactChild : Nat → Bool) :
    smallBranches start ok exactChild false = false := by simp [smallBranches]

/-- Check actual exponents directly so the completeness proof only needs an
upper bound on the exponent and the two endpoints for its power. -/
def powerBranches (p start lo hi : Nat) (ok visitExact : Nat → Bool) : Bool :=
  (List.range (hi.log2+1)).all fun e =>
    !(e%2 == 0 && decide (start ≤ e) && decide (lo ≤ p^e) && decide (p^e ≤ hi) && ok e)
      || visitExact e

theorem powerBranches_preserve (p e start lo hi : Nat) (ok child : Nat → Bool)
    (hp : 2 ≤ p) (even : e%2=0) (floor : start ≤ e)
    (left : lo ≤ p^e) (right : p^e ≤ hi) (accept : ok e=true) (keep : child e=false) :
    powerBranches p start lo hi ok child = false := by
  have bound : 2^e ≤ hi := Nat.le_trans (Nat.pow_le_pow_left hp e) right
  have pos : 0 < hi := Nat.lt_of_lt_of_le (Nat.two_pow_pos e) bound
  have index : e ≤ hi.log2 := (Nat.le_log2 (by omega)).mpr bound
  apply Bool.eq_false_iff.mpr
  intro closed
  have atE := List.all_eq_true.mp closed e (List.mem_range.mpr (by omega))
  simp [even,floor,left,right,accept,keep] at atE

def baseBranches (bases : List Nat) (used : Nat → Nat) (child : Nat → Bool) : Bool :=
  bases.all fun p => decide (p<17) || p%4 != 1 || used p != 0 || child p

theorem baseBranches_preserve {p : Nat} (bases : List Nat) (used : Nat → Nat)
    (child : Nat → Bool) (mem : p ∈ bases) (large : 17 ≤ p) (res : p%4=1)
    (available : used p=0) (survives : child p=false) :
    baseBranches bases used child = false := by
  apply Bool.eq_false_iff.mpr
  intro closed
  have atP := List.all_eq_true.mp closed p mem
  simp [show ¬p<17 by omega,res,available,survives] at atP

end Erdos1052.Fifth73.Search
