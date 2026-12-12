import OMAStatements.S_mo_102023
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Project the new row normal into the old homogeneous solution space.
The resulting vector represents the new functional on all feasible
differences. It vanishes exactly for a redundant or inconsistent row.

For the access lower bound choose all stored coefficients equal to one
and x equal to the sum of the row normals. Then x is the minimum norm
solution for b = A x and is positive on every used column. Any one
unobserved cell admits a change that destroys feasibility of x.
-/

open OMA.S_mo_102023

namespace Sparse102023

variable {m n : ℕ} {K : Type} [Field K]

lemma symm (x y : Vec n K) : ip x y = ip y x := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma subR (a x y : Vec n K) : ip a (x-y) = ip a x - ip a y := by
  simp [ip, mul_sub, Finset.sum_sub_distrib]

lemma subL (a x y : Vec n K) : ip (x-y) a = ip x a - ip y a := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

lemma addR (a x v : Vec n K) (t : K) :
    ip a (x + t • v) = ip a x + t * ip a v := by
  simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_left_comm (a i) t (v i))

lemma addL (a x v : Vec n K) (t : K) :
    ip (x + t • v) a = ip x a + t * ip v a := by
  rw [symm, addR, symm a x, symm a v]

lemma sparse (r : Row n K) (x : Vec n K) : applyRow r x = ip (normal r.1) x := by
  rcases r with ⟨l,b⟩
  change (l.map fun a => a.2 * x a.1).sum = ip (normal l) x
  induction l with
  | nil => simp [ip, normal]
  | cons a l ih =>
    rcases a with ⟨j,c⟩
    simp only [List.map_cons, List.sum_cons, ih, normal, ip, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul]
    simp

def Good (R : List (Row n K)) (x : Vec n K) : Prop :=
  ∀ r ∈ R, ip (normal r.1) x = r.2

lemma joinRow (r : Row n K) (R : List (Row n K)) (x : Vec n K) :
    Good (r :: R) x ↔ ip (normal r.1) x = r.2 ∧ Good R x := by
  simp [Good]

def Projects (R : List (Row n K)) (P : Vec n K → Vec n K) : Prop :=
  (∀ z, Good R (P z)) ∧
  ∀ z y t, Good R y → Good R t → ip (z - P z) (y - t) = 0

variable {R : List (Row n K)} {P : Vec n K → Vec n K}

lemma represents (hp : Projects R P) (a y t : Vec n K)
    (hy : Good R y) (ht : Good R t) :
    ip (P a - P 0) (y-t) = ip a (y-t) := by
  have h := hp.2 a y t hy ht
  have k := hp.2 0 y t hy ht
  rw [subL] at h k ⊢
  have z : ip (0 : Vec n K) (y-t) = 0 := by simp [ip]
  rw [z] at k
  rw [sub_eq_zero.mp k |>.symm, sub_zero, ← sub_eq_zero.mp h]

lemma update (hp : Projects R P) (r : Row n K)
    (hd : ip (normal r.1) (P (normal r.1) - P 0) ≠ 0) :
    Projects (r :: R) (fun z => P z +
      ((r.2 - ip (normal r.1) (P z)) / ip (normal r.1) (P (normal r.1) - P 0)) •
        (P (normal r.1) - P 0)) := by
  constructor
  · intro z
    apply (joinRow _ _ _).mpr
    constructor
    · rw [addR, div_mul_cancel₀ _ hd, add_sub_cancel]
    · intro s hs
      rw [addR, subR (normal s.1), hp.1 z s hs, hp.1 (normal r.1) s hs, hp.1 0 s hs,
        sub_self, mul_zero, add_zero]
  · intro z y t hy ht
    obtain ⟨ey,gy⟩ := (joinRow _ _ _).mp hy
    obtain ⟨et,gt⟩ := (joinRow _ _ _).mp ht
    have h := hp.2 z y t gy gt
    rw [subL] at h
    rw [subL, addL, represents hp _ _ _ gy gt, subR (normal r.1) y t, ey, et,
      sub_self, mul_zero, add_zero]
    exact h

section Ordered
variable [LinearOrder K] [IsStrictOrderedRing K]

lemma strict_sq {x : Vec n K} (hx : x ≠ 0) : 0 < ip x x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

lemma unique_best (z x y : Vec n K) (hne : y ≠ x) (h : ip (z-x) (y-x) = 0) :
    ip (z-x) (z-x) < ip (z-y) (z-y) := by
  have hy := strict_sq (sub_ne_zero.mpr hne)
  have h' := (symm (y-x) (z-x)).trans h
  rw [show z-y = (z-x)-(y-x) by rw [sub_sub_sub_cancel_right],
    subL _ (z-x) (y-x), subR (z-x) (z-x) (y-x), subR (y-x), h, h']
  simpa using lt_add_of_pos_right (ip (z-x) (z-x)) hy

lemma redundant (hp : Projects R P) (a : Vec n K)
    (hd : ip a (P a - P 0) = 0) (y : Vec n K) (hy : Good R y) :
    ip a y = ip a (P 0) := by
  have h := (represents hp a _ _ (hp.1 a) (hp.1 0)).trans hd
  have he : P a - P 0 = 0 := by
    by_contra hn
    exact (strict_sq hn).ne' h
  have k := represents hp a _ _ hy (hp.1 0)
  rw [he, subR a] at k
  exact sub_eq_zero.mp (by simpa [ip] using k.symm)

section Solver
variable [DecidableEq K]

lemma solve_rows (rs : List (Row n K)) :
    (build rs = none ∧ ¬ ∃ x, Good rs x) ∨
    ∃ P, build rs = some P ∧ Projects rs P := by
  induction rs with
  | nil =>
    right
    exact ⟨id, rfl, by simp [Projects, Good, ip]⟩
  | cons r rs ih =>
    rcases ih with ⟨e,h⟩ | ⟨P,e,hp⟩
    · left
      refine ⟨by simp [build,e], ?_⟩
      rintro ⟨x,hx⟩
      exact h ⟨x, ((joinRow _ _ _).mp hx).2⟩
    simp only [build, e, Option.bind_some, extend, sparse]
    by_cases hd : ip (normal r.1) (P (normal r.1) - P 0) = 0
    · rw [if_pos hd]
      by_cases he : ip (normal r.1) (P 0) = r.2
      · rw [if_pos he]
        right
        refine ⟨P, rfl, fun z => (joinRow _ _ _).mpr
          ⟨(redundant hp _ hd _ (hp.1 z)).trans he, hp.1 z⟩, ?_⟩
        exact fun z y t hy ht => hp.2 z y t ((joinRow _ _ _).mp hy).2
          ((joinRow _ _ _).mp ht).2
      · rw [if_neg he]
        left
        refine ⟨rfl, ?_⟩
        rintro ⟨x,hx⟩
        obtain ⟨ex,gx⟩ := (joinRow _ _ _).mp hx
        exact he ((redundant hp _ hd _ gx).symm.trans ex)
    · rw [if_neg hd]
      exact Or.inr ⟨_, rfl, update hp r hd⟩

end Solver
end Ordered

lemma inputs (S : Pattern m n) (w : Cell m n → K) (x : Vec n K) :
    Good ((List.finRange m).map (fetch S w)) x ↔ Fits S w x := by
  simp [Good, Fits, ← sparse, fetch, applyRow, Function.comp_def]

lemma count_reads (S : Pattern m n) :
    (schedule S).length = m + ∑ i, (S i).length := by
  simp only [schedule, List.length_flatMap, List.length_cons, List.length_map]
  rw [← List.sum_toFinset _ (List.nodup_finRange m), List.toFinset_finRange,
    Finset.sum_add_distrib]
  simp [add_comm]

lemma enough [DecidableEq K] (S : Pattern m n) (w u : Cell m n → K)
    (h : ∀ c ∈ schedule S, w c = u c) : solve S w = solve S u := by
  unfold solve
  apply congrArg build
  apply List.map_inj_left.mpr
  intro i hi
  have rhs := h (i,none) (List.mem_flatMap.mpr ⟨i,hi,List.mem_cons_self⟩)
  unfold fetch
  dsimp only
  rw [rhs]
  apply congrArg (fun terms => (terms, u (i,none)))
  apply List.map_inj_left.mpr
  intro j hj
  have a := h (i,some j) (List.mem_flatMap.mpr
    ⟨i,hi,List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j,hj,rfl⟩))⟩)
  exact congrArg (fun v => (j,v)) a

lemma no_repeats (S : Pattern m n) (hs : ∀ i, (S i).Nodup) : (schedule S).Nodup := by
  unfold schedule
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.nodup_cons.mpr
    exact ⟨by simp, (hs i).map (by intro j k e; simpa using e)⟩
  · apply (List.nodup_finRange m).pairwise_of_forall_ne
    intro i _ j _ h
    apply List.disjoint_left.mpr
    rintro ⟨k,t⟩
    simp only [List.mem_cons, List.mem_map, Prod.mk.injEq]
    rintro (⟨rfl,_⟩ | ⟨_,_,rfl,_⟩) (⟨e,_⟩ | ⟨_,_,e,_⟩) <;> exact h (by solve | exact e | exact e.symm)

def unitRow (K : Type) [Field K] (l : List (Fin n)) : Vec n K :=
  normal (l.map fun j => (j, (1 : K)))

section Positive
variable [LinearOrder K] [IsStrictOrderedRing K]

lemma entries (l : List (Fin n)) (j : Fin n) :
    0 ≤ unitRow K l j ∧ (j ∈ l → 0 < unitRow K l j) := by
  induction l with
  | nil => simp [unitRow, normal]
  | cons i l ih =>
    change 0 ≤ (if i = j then (1 : K) else 0) + unitRow K l j ∧
      (j ∈ i :: l → 0 < (if i = j then (1 : K) else 0) + unitRow K l j)
    by_cases h : i = j
    · rw [if_pos h]
      exact ⟨add_nonneg zero_le_one ih.1, fun _ => add_pos_of_pos_of_nonneg one_pos ih.1⟩
    · rw [if_neg h, zero_add]
      exact ⟨ih.1, fun q => ih.2 ((List.mem_cons.mp q).resolve_left (Ne.symm h))⟩

def testPoint (S : Pattern m n) (K : Type) [Field K] : Vec n K :=
  fun j => ∑ i, unitRow K (S i) j

lemma used_pos (S : Pattern m n) (i : Fin m) (j : Fin n) (h : j ∈ S i) :
    0 < testPoint S K j :=
  Finset.sum_pos' (fun k _ => (entries (K := K) (S k) j).1)
    ⟨i, Finset.mem_univ _, (entries (S i) j).2 h⟩

end Positive

def hard (S : Pattern m n) (K : Type) [Field K] (c : Cell m n) : K :=
  match c.2 with
  | none => ip (unitRow K (S c.1)) (testPoint S K)
  | some _ => 1

lemma on_ones (l : List (Fin n)) (x : Vec n K) :
    (l.map (fun j => 1 * x j)).sum = ip (unitRow K l) x := by
  simpa [unitRow, applyRow, Function.comp_def] using
    (sparse (K := K) ((l.map fun j => (j, (1 : K))), 0) x)

lemma hard_fits (S : Pattern m n) (x : Vec n K) :
    Fits S (hard S K) x ↔ ∀ i, ip (unitRow K (S i)) x =
      ip (unitRow K (S i)) (testPoint S K) := by
  unfold Fits
  simp only [hard, on_ones]

section Minimum
variable [LinearOrder K] [IsStrictOrderedRing K]

lemma hard_best (S : Pattern m n) : Best S (hard S K) 0 (testPoint S K) := by
  refine ⟨(hard_fits _ _).mpr (fun _ => rfl), ?_⟩
  intro y hy hne
  apply unique_best _ _ _ hne
  rw [subL, show ip (0 : Vec n K) (y - testPoint S K) = 0 by simp [ip]]
  have hz : ip (testPoint S K) (y - testPoint S K) =
      ∑ i, ip (unitRow K (S i)) (y - testPoint S K) := by
    simp only [ip, testPoint, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hz]
  simp only [subR, (hard_fits _ _).mp hy, sub_self, Finset.sum_const_zero]

lemma bump (l : List (Fin n)) (j : Fin n) (x : Vec n K)
    (hj : 0 < x j) (h : j ∈ l) :
    (l.map fun k => 1 * x k).sum <
      (l.map fun k => (if k = j then (2 : K) else 1) * x k).sum := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases he : k = j
    · subst k
      rw [if_pos rfl, two_mul, one_mul]
      have inc : x j < x j + x j := lt_add_of_pos_right _ hj
      by_cases hm : j ∈ l
      · exact add_lt_add inc (ih hm)
      · have e : l.map (fun k => (if k = j then (2 : K) else 1) * x k) =
            l.map (fun k => 1 * x k) :=
          List.map_inj_left.mpr fun k hk => by
            rw [if_neg (show k ≠ j from fun ek => hm (ek ▸ hk))]
        rw [e]
        exact add_lt_add_left inc _
    · rw [if_neg he]
      exact add_lt_add_right (ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))) _

end Minimum

def changeCell (S : Pattern m n) (c p : Cell m n) : K :=
  if p = c then hard S K p + 1 else hard S K p

lemma legal_change (S : Pattern m n) (c : Cell m n) :
    Legal S (changeCell (K := K) S c) := by
  intro i j _
  unfold changeCell
  split
  · exact ⟨2, by decide, by simp [hard, one_add_one_eq_two]⟩
  · exact ⟨1, by decide, by simp [hard]⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma destroys (S : Pattern m n) (c : Cell m n) (hc : c ∈ schedule S) :
    ¬ Fits S (changeCell S c) (testPoint S K) := by
  intro hf
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hc
  rcases List.mem_cons.mp hi with h | h
  · subst c
    have hf' := hf i
    simp only [changeCell, Prod.mk.injEq, reduceCtorEq, and_false,
      if_false, if_true, hard, on_ones] at hf'
    exact (lt_add_of_pos_right _ one_pos).ne hf'
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have hf' := hf i
    have lt := bump (S i) j (testPoint S K) (used_pos S i j hj) hj
    rw [on_ones] at lt
    simp [changeCell, hard, one_add_one_eq_two] at hf'
    apply lt.ne'
    simpa using hf'

lemma lower (S : Pattern m n) (hs : ∀ i, (S i).Nodup) : Sharp S K := by
  refine ⟨hard S K, testPoint S K, ?_, hard_best S, ?_⟩
  · exact fun _ _ _ => ⟨1, by decide, by simp [hard]⟩
  · intro L h
    apply (no_repeats S hs).length_le_of_subset
    intro c hc
    by_contra he
    apply destroys (K := K) S c hc
    apply h _ (legal_change S c)
    intro p hp
    exact if_neg (show p ≠ c from fun e => he (e ▸ hp))

end Sparse102023

open Sparse102023

theorem OMA.solution : type_of% @OMA.S_mo_102023.main := by
  intro m n K _ _ _ _ S hs
  refine ⟨no_repeats S hs, count_reads S, enough S, lower S hs, ?_⟩
  intro w
  rcases solve_rows ((List.finRange m).map (fetch S w)) with ⟨e,h⟩ | ⟨P,e,hp⟩
  · left
    exact ⟨e, fun ⟨x,hx⟩ => h ⟨x,(inputs S w x).mpr hx⟩⟩
  right
  refine ⟨P,e,fun z => ⟨(inputs S w _).mp (hp.1 z), ?_⟩⟩
  intro y hy hne
  exact unique_best _ _ _ hne (hp.2 z y (P z) ((inputs S w y).mpr hy) (hp.1 z))
