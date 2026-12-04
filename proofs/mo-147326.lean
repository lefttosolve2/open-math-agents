import OMAStatements.S_mo_147326
import Mathlib

namespace D8DominoSplit
open OMA.S_mo_147326
def uc (L : List (List ℕ)) : ℕ := (L.filter (fun t => tilings t=1)).length
def row (N k : ℕ) : ℕ := uc ((partsAux (N-1) (N-(k+1)) (k+1)).map (fun t => (k+1)::t))
lemma uc_flatMap {α : Type*} (L : List α) (f : α → List (List ℕ)) :
    uc (L.flatMap f)=(L.map (fun a => uc (f a))).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change ((f a ++ L.flatMap f).filter (fun t => tilings t=1)).length =
      uc (f a)+(L.map (fun a => uc (f a))).sum
    rw [List.filter_append,List.length_append]
    exact congrArg (fun z => uc (f a)+z) ih
lemma split (N : ℕ) (h : N ≠ 0) : uc (partitions N)=((List.range N).map (row N)).sum := by
  cases N with
  | zero => exact (h rfl).elim
  | succ N =>
    rw [partitions,partsAux]
    simp only [Nat.succ_ne_zero,if_false,min_self]
    rw [uc_flatMap]
    rfl


def cmb (a b : ℕ) : ℕ := if a=2 then 2 else min 2 (a+b)
def capAux : ℕ → List (ℕ × ℕ) → ℕ
  | _,[] => 1
  | 0,_::_ => 0
  | f+1,(i,j)::r =>
      cmb (if (i,j+1) ∈ r then capAux f (r.erase (i,j+1)) else 0)
        (if (i+1,j) ∈ r then capAux f (r.erase (i+1,j)) else 0)
lemma cmb_spec (a b : ℕ) : cmb (min 2 a) (min 2 b)=min 2 (a+b) := by
  by_cases ha : 2 ≤ a
  · have hs : 2 ≤ a+b := by omega
    unfold cmb
    rw [Nat.min_eq_left ha,if_pos rfl,Nat.min_eq_left hs]
  · have ha' : a ≤ 2 := by omega
    rw [Nat.min_eq_right ha']
    unfold cmb
    rw [if_neg (by omega)]
    by_cases hb : 2 ≤ b
    · have hs : 2 ≤ a+b := by omega
      have hs' : 2 ≤ a+2 := by omega
      rw [Nat.min_eq_left hb,Nat.min_eq_left hs',Nat.min_eq_left hs]
    · rw [Nat.min_eq_right (by omega : b ≤ 2)]
lemma cap_spec (f : ℕ) (l : List (ℕ × ℕ)) : capAux f l=min 2 (tilingsAux f l) := by
  induction f generalizing l with
  | zero => cases l <;> rfl
  | succ f ih =>
    cases l with
    | nil => rfl
    | cons p r =>
      rcases p with ⟨i,j⟩
      change cmb (if (i,j+1) ∈ r then capAux f (r.erase (i,j+1)) else 0)
        (if (i+1,j) ∈ r then capAux f (r.erase (i+1,j)) else 0)=
        min 2 ((if (i,j+1) ∈ r then tilingsAux f (r.erase (i,j+1)) else 0)+
        (if (i+1,j) ∈ r then tilingsAux f (r.erase (i+1,j)) else 0))
      have hr : (if (i,j+1) ∈ r then capAux f (r.erase (i,j+1)) else 0)=
          min 2 (if (i,j+1) ∈ r then tilingsAux f (r.erase (i,j+1)) else 0) := by
        split_ifs <;> simp [ih]
      have hd : (if (i+1,j) ∈ r then capAux f (r.erase (i+1,j)) else 0)=
          min 2 (if (i+1,j) ∈ r then tilingsAux f (r.erase (i+1,j)) else 0) := by
        split_ifs <;> simp [ih]
      rw [hr,hd,cmb_spec]
lemma cap_one (f : ℕ) (l : List (ℕ × ℕ)) : capAux f l=1 ↔ tilingsAux f l=1 := by
  rw [cap_spec]
  omega
lemma uc_fast (L : List (List ℕ)) : uc L=(L.filter (fun t => capAux t.sum (cells t)=1)).length := by
  simp only [uc,tilings]
  simp_rw [← cap_one]

def row_fast (N k : ℕ) : ℕ :=
  (((partsAux (N-1) (N-(k+1)) (k+1)).map (fun t => (k+1)::t)).filter
    (fun t => capAux t.sum (cells t)=1)).length
lemma row_eq_fast (N k : ℕ) : row N k=row_fast N k := by
  unfold row row_fast
  exact uc_fast _
lemma split_fast (N : ℕ) (h : N ≠ 0) :
    uc (partitions N)=((List.range N).map (row_fast N)).sum := by
  rw [split N h]
  have he : row N=row_fast N := funext (row_eq_fast N)
  rw [he]

set_option maxHeartbeats 2000000 in
def row_2_0 : row_fast (2 * 1) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_2_1 : row_fast (2 * 1) 1=1 := by
  unfold row_fast
  decide +kernel

lemma case_1 : ((partitions (2 * 1)).filter (fun t => tilings t=1)).length = 2*(partitions 1).length := by
  have hl : ((List.range (2 * 1)).map (row_fast (2 * 1)))=([1,1] : List ℕ) :=
    (congrArg₂ List.cons row_2_0 (congrArg₂ List.cons row_2_1 (Eq.refl ([] : List ℕ))))
  have hs : ([1,1] : List ℕ).sum=2*(partitions 1).length := by decide +kernel
  exact (split_fast (2 * 1) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_4_0 : row_fast (2 * 2) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_4_1 : row_fast (2 * 2) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_4_2 : row_fast (2 * 2) 2=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_4_3 : row_fast (2 * 2) 3=1 := by
  unfold row_fast
  decide +kernel

lemma case_2 : ((partitions (2 * 2)).filter (fun t => tilings t=1)).length = 2*(partitions 2).length := by
  have hl : ((List.range (2 * 2)).map (row_fast (2 * 2)))=([1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_4_0 (congrArg₂ List.cons row_4_1 (congrArg₂ List.cons row_4_2 (congrArg₂ List.cons row_4_3 (Eq.refl ([] : List ℕ))))))
  have hs : ([1,1,1,1] : List ℕ).sum=2*(partitions 2).length := by decide +kernel
  exact (split_fast (2 * 2) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_6_0 : row_fast (2 * 3) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_6_1 : row_fast (2 * 3) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_6_2 : row_fast (2 * 3) 2=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_6_3 : row_fast (2 * 3) 3=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_6_4 : row_fast (2 * 3) 4=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_6_5 : row_fast (2 * 3) 5=1 := by
  unfold row_fast
  decide +kernel

lemma case_3 : ((partitions (2 * 3)).filter (fun t => tilings t=1)).length = 2*(partitions 3).length := by
  have hl : ((List.range (2 * 3)).map (row_fast (2 * 3)))=([1,1,1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_6_0 (congrArg₂ List.cons row_6_1 (congrArg₂ List.cons row_6_2 (congrArg₂ List.cons row_6_3 (congrArg₂ List.cons row_6_4 (congrArg₂ List.cons row_6_5 (Eq.refl ([] : List ℕ))))))))
  have hs : ([1,1,1,1,1,1] : List ℕ).sum=2*(partitions 3).length := by decide +kernel
  exact (split_fast (2 * 3) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_8_0 : row_fast (2 * 4) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_8_1 : row_fast (2 * 4) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_8_2 : row_fast (2 * 4) 2=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_8_3 : row_fast (2 * 4) 3=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_8_4 : row_fast (2 * 4) 4=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_8_5 : row_fast (2 * 4) 5=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_8_6 : row_fast (2 * 4) 6=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_8_7 : row_fast (2 * 4) 7=1 := by
  unfold row_fast
  decide +kernel

lemma case_4 : ((partitions (2 * 4)).filter (fun t => tilings t=1)).length = 2*(partitions 4).length := by
  have hl : ((List.range (2 * 4)).map (row_fast (2 * 4)))=([1,1,2,2,1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_8_0 (congrArg₂ List.cons row_8_1 (congrArg₂ List.cons row_8_2 (congrArg₂ List.cons row_8_3 (congrArg₂ List.cons row_8_4 (congrArg₂ List.cons row_8_5 (congrArg₂ List.cons row_8_6 (congrArg₂ List.cons row_8_7 (Eq.refl ([] : List ℕ))))))))))
  have hs : ([1,1,2,2,1,1,1,1] : List ℕ).sum=2*(partitions 4).length := by decide +kernel
  exact (split_fast (2 * 4) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_10_0 : row_fast (2 * 5) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_1 : row_fast (2 * 5) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_2 : row_fast (2 * 5) 2=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_3 : row_fast (2 * 5) 3=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_4 : row_fast (2 * 5) 4=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_5 : row_fast (2 * 5) 5=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_6 : row_fast (2 * 5) 6=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_7 : row_fast (2 * 5) 7=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_8 : row_fast (2 * 5) 8=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_10_9 : row_fast (2 * 5) 9=1 := by
  unfold row_fast
  decide +kernel

lemma case_5 : ((partitions (2 * 5)).filter (fun t => tilings t=1)).length = 2*(partitions 5).length := by
  have hl : ((List.range (2 * 5)).map (row_fast (2 * 5)))=([1,1,2,2,2,2,1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_10_0 (congrArg₂ List.cons row_10_1 (congrArg₂ List.cons row_10_2 (congrArg₂ List.cons row_10_3 (congrArg₂ List.cons row_10_4 (congrArg₂ List.cons row_10_5 (congrArg₂ List.cons row_10_6 (congrArg₂ List.cons row_10_7 (congrArg₂ List.cons row_10_8 (congrArg₂ List.cons row_10_9 (Eq.refl ([] : List ℕ))))))))))))
  have hs : ([1,1,2,2,2,2,1,1,1,1] : List ℕ).sum=2*(partitions 5).length := by decide +kernel
  exact (split_fast (2 * 5) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_12_0 : row_fast (2 * 6) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_1 : row_fast (2 * 6) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_2 : row_fast (2 * 6) 2=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_3 : row_fast (2 * 6) 3=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_4 : row_fast (2 * 6) 4=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_5 : row_fast (2 * 6) 5=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_6 : row_fast (2 * 6) 6=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_7 : row_fast (2 * 6) 7=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_8 : row_fast (2 * 6) 8=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_9 : row_fast (2 * 6) 9=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_10 : row_fast (2 * 6) 10=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_12_11 : row_fast (2 * 6) 11=1 := by
  unfold row_fast
  decide +kernel

lemma case_6 : ((partitions (2 * 6)).filter (fun t => tilings t=1)).length = 2*(partitions 6).length := by
  have hl : ((List.range (2 * 6)).map (row_fast (2 * 6)))=([1,1,3,3,3,3,2,2,1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_12_0 (congrArg₂ List.cons row_12_1 (congrArg₂ List.cons row_12_2 (congrArg₂ List.cons row_12_3 (congrArg₂ List.cons row_12_4 (congrArg₂ List.cons row_12_5 (congrArg₂ List.cons row_12_6 (congrArg₂ List.cons row_12_7 (congrArg₂ List.cons row_12_8 (congrArg₂ List.cons row_12_9 (congrArg₂ List.cons row_12_10 (congrArg₂ List.cons row_12_11 (Eq.refl ([] : List ℕ))))))))))))))
  have hs : ([1,1,3,3,3,3,2,2,1,1,1,1] : List ℕ).sum=2*(partitions 6).length := by decide +kernel
  exact (split_fast (2 * 6) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_14_0 : row_fast (2 * 7) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_1 : row_fast (2 * 7) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_2 : row_fast (2 * 7) 2=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_3 : row_fast (2 * 7) 3=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_4 : row_fast (2 * 7) 4=4 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_5 : row_fast (2 * 7) 5=4 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_6 : row_fast (2 * 7) 6=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_7 : row_fast (2 * 7) 7=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_8 : row_fast (2 * 7) 8=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_9 : row_fast (2 * 7) 9=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_10 : row_fast (2 * 7) 10=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_11 : row_fast (2 * 7) 11=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_12 : row_fast (2 * 7) 12=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_14_13 : row_fast (2 * 7) 13=1 := by
  unfold row_fast
  decide +kernel

lemma case_7 : ((partitions (2 * 7)).filter (fun t => tilings t=1)).length = 2*(partitions 7).length := by
  have hl : ((List.range (2 * 7)).map (row_fast (2 * 7)))=([1,1,3,3,4,4,3,3,2,2,1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_14_0 (congrArg₂ List.cons row_14_1 (congrArg₂ List.cons row_14_2 (congrArg₂ List.cons row_14_3 (congrArg₂ List.cons row_14_4 (congrArg₂ List.cons row_14_5 (congrArg₂ List.cons row_14_6 (congrArg₂ List.cons row_14_7 (congrArg₂ List.cons row_14_8 (congrArg₂ List.cons row_14_9 (congrArg₂ List.cons row_14_10 (congrArg₂ List.cons row_14_11 (congrArg₂ List.cons row_14_12 (congrArg₂ List.cons row_14_13 (Eq.refl ([] : List ℕ))))))))))))))))
  have hs : ([1,1,3,3,4,4,3,3,2,2,1,1,1,1] : List ℕ).sum=2*(partitions 7).length := by decide +kernel
  exact (split_fast (2 * 7) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_16_0 : row_fast (2 * 8) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_1 : row_fast (2 * 8) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_2 : row_fast (2 * 8) 2=4 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_3 : row_fast (2 * 8) 3=4 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_4 : row_fast (2 * 8) 4=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_5 : row_fast (2 * 8) 5=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_6 : row_fast (2 * 8) 6=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_7 : row_fast (2 * 8) 7=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_8 : row_fast (2 * 8) 8=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_9 : row_fast (2 * 8) 9=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_10 : row_fast (2 * 8) 10=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_11 : row_fast (2 * 8) 11=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_12 : row_fast (2 * 8) 12=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_13 : row_fast (2 * 8) 13=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_14 : row_fast (2 * 8) 14=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_16_15 : row_fast (2 * 8) 15=1 := by
  unfold row_fast
  decide +kernel

lemma case_8 : ((partitions (2 * 8)).filter (fun t => tilings t=1)).length = 2*(partitions 8).length := by
  have hl : ((List.range (2 * 8)).map (row_fast (2 * 8)))=([1,1,4,4,5,5,5,5,3,3,2,2,1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_16_0 (congrArg₂ List.cons row_16_1 (congrArg₂ List.cons row_16_2 (congrArg₂ List.cons row_16_3 (congrArg₂ List.cons row_16_4 (congrArg₂ List.cons row_16_5 (congrArg₂ List.cons row_16_6 (congrArg₂ List.cons row_16_7 (congrArg₂ List.cons row_16_8 (congrArg₂ List.cons row_16_9 (congrArg₂ List.cons row_16_10 (congrArg₂ List.cons row_16_11 (congrArg₂ List.cons row_16_12 (congrArg₂ List.cons row_16_13 (congrArg₂ List.cons row_16_14 (congrArg₂ List.cons row_16_15 (Eq.refl ([] : List ℕ))))))))))))))))))
  have hs : ([1,1,4,4,5,5,5,5,3,3,2,2,1,1,1,1] : List ℕ).sum=2*(partitions 8).length := by decide +kernel
  exact (split_fast (2 * 8) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_18_0 : row_fast (2 * 9) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_1 : row_fast (2 * 9) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_2 : row_fast (2 * 9) 2=4 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_3 : row_fast (2 * 9) 3=4 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_4 : row_fast (2 * 9) 4=7 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_5 : row_fast (2 * 9) 5=7 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_6 : row_fast (2 * 9) 6=6 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_7 : row_fast (2 * 9) 7=6 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_8 : row_fast (2 * 9) 8=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_9 : row_fast (2 * 9) 9=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_10 : row_fast (2 * 9) 10=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_11 : row_fast (2 * 9) 11=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_12 : row_fast (2 * 9) 12=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_13 : row_fast (2 * 9) 13=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_14 : row_fast (2 * 9) 14=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_15 : row_fast (2 * 9) 15=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_16 : row_fast (2 * 9) 16=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_18_17 : row_fast (2 * 9) 17=1 := by
  unfold row_fast
  decide +kernel

lemma case_9 : ((partitions (2 * 9)).filter (fun t => tilings t=1)).length = 2*(partitions 9).length := by
  have hl : ((List.range (2 * 9)).map (row_fast (2 * 9)))=([1,1,4,4,7,7,6,6,5,5,3,3,2,2,1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_18_0 (congrArg₂ List.cons row_18_1 (congrArg₂ List.cons row_18_2 (congrArg₂ List.cons row_18_3 (congrArg₂ List.cons row_18_4 (congrArg₂ List.cons row_18_5 (congrArg₂ List.cons row_18_6 (congrArg₂ List.cons row_18_7 (congrArg₂ List.cons row_18_8 (congrArg₂ List.cons row_18_9 (congrArg₂ List.cons row_18_10 (congrArg₂ List.cons row_18_11 (congrArg₂ List.cons row_18_12 (congrArg₂ List.cons row_18_13 (congrArg₂ List.cons row_18_14 (congrArg₂ List.cons row_18_15 (congrArg₂ List.cons row_18_16 (congrArg₂ List.cons row_18_17 (Eq.refl ([] : List ℕ))))))))))))))))))))
  have hs : ([1,1,4,4,7,7,6,6,5,5,3,3,2,2,1,1,1,1] : List ℕ).sum=2*(partitions 9).length := by decide +kernel
  exact (split_fast (2 * 9) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


set_option maxHeartbeats 2000000 in
def row_20_0 : row_fast (2 * 10) 0=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_1 : row_fast (2 * 10) 1=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_2 : row_fast (2 * 10) 2=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_3 : row_fast (2 * 10) 3=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_4 : row_fast (2 * 10) 4=8 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_5 : row_fast (2 * 10) 5=8 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_6 : row_fast (2 * 10) 6=9 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_7 : row_fast (2 * 10) 7=9 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_8 : row_fast (2 * 10) 8=7 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_9 : row_fast (2 * 10) 9=7 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_10 : row_fast (2 * 10) 10=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_11 : row_fast (2 * 10) 11=5 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_12 : row_fast (2 * 10) 12=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_13 : row_fast (2 * 10) 13=3 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_14 : row_fast (2 * 10) 14=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_15 : row_fast (2 * 10) 15=2 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_16 : row_fast (2 * 10) 16=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_17 : row_fast (2 * 10) 17=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_18 : row_fast (2 * 10) 18=1 := by
  unfold row_fast
  decide +kernel

set_option maxHeartbeats 2000000 in
def row_20_19 : row_fast (2 * 10) 19=1 := by
  unfold row_fast
  decide +kernel

lemma case_10 : ((partitions (2 * 10)).filter (fun t => tilings t=1)).length = 2*(partitions 10).length := by
  have hl : ((List.range (2 * 10)).map (row_fast (2 * 10)))=([1,1,5,5,8,8,9,9,7,7,5,5,3,3,2,2,1,1,1,1] : List ℕ) :=
    (congrArg₂ List.cons row_20_0 (congrArg₂ List.cons row_20_1 (congrArg₂ List.cons row_20_2 (congrArg₂ List.cons row_20_3 (congrArg₂ List.cons row_20_4 (congrArg₂ List.cons row_20_5 (congrArg₂ List.cons row_20_6 (congrArg₂ List.cons row_20_7 (congrArg₂ List.cons row_20_8 (congrArg₂ List.cons row_20_9 (congrArg₂ List.cons row_20_10 (congrArg₂ List.cons row_20_11 (congrArg₂ List.cons row_20_12 (congrArg₂ List.cons row_20_13 (congrArg₂ List.cons row_20_14 (congrArg₂ List.cons row_20_15 (congrArg₂ List.cons row_20_16 (congrArg₂ List.cons row_20_17 (congrArg₂ List.cons row_20_18 (congrArg₂ List.cons row_20_19 (Eq.refl ([] : List ℕ))))))))))))))))))))))
  have hs : ([1,1,5,5,8,8,9,9,7,7,5,5,3,3,2,2,1,1,1,1] : List ℕ).sum=2*(partitions 10).length := by decide +kernel
  exact (split_fast (2 * 10) (by decide)).trans ((congrArg (fun l : List ℕ => l.sum) hl).trans hs)


lemma full : type_of% @OMA.S_mo_147326.main := by
  intro n hn
  have h1 := (Finset.mem_Icc.mp hn).1
  have h2 := (Finset.mem_Icc.mp hn).2
  interval_cases n
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
end D8DominoSplit

theorem OMA.solution : type_of% @OMA.S_mo_147326.main := D8DominoSplit.full
