import OMAStatements.S_mo_378452
import Mathlib

namespace OMA.S_mo_378452
private theorem decomp (Q : QModel) (x y : Q.M) (n : ℕ) (h : Q.add x y = num Q n) :
    ∃ i j : ℕ, x = num Q i ∧ y = num Q j ∧ i+j=n := by
  induction n generalizing x y with
  | zero =>
    rcases Q.pred y with rfl | ⟨z,rfl⟩
    · exact ⟨0,0,(Q.az x).symm.trans h,rfl,rfl⟩
    · rw [Q.asu] at h
      exact (Q.nz _ h).elim
  | succ n ih =>
    rcases Q.pred y with rfl | ⟨z,rfl⟩
    · exact ⟨n+1,0,(Q.az x).symm.trans h,rfl,rfl⟩
    · rw [Q.asu, num] at h
      obtain ⟨i,j,hi,hj,hs⟩ := ih x z (Q.inj h)
      exact ⟨i,j+1,hi,congrArg Q.succ hj,by omega⟩

private theorem sqStd (Q : QModel) (x : Q.M) {n : ℕ} (h : Q.mul x x = num Q n) : ∃ a, x = num Q a := by
  rcases Q.pred x with rfl | ⟨z,rfl⟩
  · exact ⟨0,rfl⟩
  · rw [Q.msu] at h
    obtain ⟨_,j,_,hj,_⟩ := decomp Q _ _ n h
    exact ⟨j,hj⟩

private theorem numInj (Q : QModel) : Function.Injective (num Q) := by
  intro a b h
  induction a generalizing b with
  | zero => cases b with
            | zero => rfl
            | succ b => exact (Q.nz _ h.symm).elim
  | succ a ih => cases b with
                 | zero => exact (Q.nz _ h).elim
                 | succ b => exact congrArg Nat.succ (ih (Q.inj h))

private theorem addNum (Q : QModel) (a b : ℕ) : Q.add (num Q a) (num Q b) = num Q (a+b) := by
  induction b with
  | zero => exact Q.az _
  | succ b ih => exact (Q.asu _ _).trans (congrArg Q.succ ih)

private theorem mulNum (Q : QModel) (a b : ℕ) : Q.mul (num Q a) (num Q b) = num Q (a*b) := by
  induction b with
  | zero => simpa [num] using Q.mz (num Q a)
  | succ b ih => rw [num, Q.msu, ih, addNum, Nat.mul_succ]
end OMA.S_mo_378452

open OMA.S_mo_378452 in
theorem OMA.solution : type_of% @OMA.S_mo_378452.main := by
  intro Q n
  constructor
  · intro x y h
    obtain ⟨i,j,hi,hj,_⟩ := decomp Q _ _ n h
    obtain ⟨a,rfl⟩ := sqStd Q x hi
    obtain ⟨b,rfl⟩ := sqStd Q y hj
    refine ⟨a,b,rfl,rfl,numInj Q ?_⟩
    simpa only [represents,mulNum,addNum,pow_two] using h
  · constructor
    · rintro ⟨x,y,h⟩
      obtain ⟨i,j,hi,hj,_⟩ := decomp Q _ _ n h
      obtain ⟨a,rfl⟩ := sqStd Q x hi
      obtain ⟨b,rfl⟩ := sqStd Q y hj
      apply Nat.eq_sq_add_sq_iff.mp
      refine ⟨a,b,numInj Q ?_⟩
      simpa only [represents,mulNum,addNum,pow_two] using h.symm
    · intro h
      obtain ⟨a,b,e⟩ := Nat.eq_sq_add_sq_iff.mpr h
      exact ⟨num Q a,num Q b,by simp only [represents,mulNum,addNum, e,pow_two]⟩
