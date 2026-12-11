import OMAStatements.S_mo_283962
import Mathlib

open OMA.S_mo_283962
open scoped BigOperators

namespace OMA.P_mo_283962

lemma finSum_eq_sum {K : Type} [Field K] {m : Nat} (f : Fin m → K) :
    finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    exact congrArg (fun x => f 0 + x) (ih (fun i => f i.succ))

lemma curve_n {K : Type} [Field K] (n : Nat) (a : Fin (n+1) → K) (t : K) :
    starrCurve n a t ⟨n, by omega⟩ = a (Fin.last n) * t := by
  simp [starrCurve]
  left
  rfl

lemma curve_last {K : Type} [Field K] (n : Nat) (a : Fin (n+1) → K) (t : K) :
    starrCurve n a t ⟨n+1, by omega⟩ = a (Fin.last n) * (1-t) := by
  simp [starrCurve, show ¬ n+1 < n by omega, show n+1 ≠ n by omega]
  left
  rfl

lemma curve_sum {K : Type} [Field K] (n : Nat) (a : Fin (n+1) → K) (t : K) :
    finSum (starrCurve n a t) = finSum a := by
  rw [finSum_eq_sum, finSum_eq_sum]
  rw [Fin.sum_univ_castSucc (starrCurve n a t)]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n+1) => starrCurve n a t i.castSucc)]
  rw [Fin.sum_univ_castSucc a]
  have h : (∑ i : Fin n, starrCurve n a t i.castSucc.castSucc) =
      ∑ i : Fin n, a i.castSucc := by
    apply Finset.sum_congr rfl
    intro i _
    simp [starrCurve, i.isLt]
    rfl
  rw [h]
  rw [show starrCurve n a t (Fin.last n).castSucc = a (Fin.last n) * t from curve_n n a t]
  rw [show starrCurve n a t (Fin.last (n+1)) = a (Fin.last n) * (1-t) from curve_last n a t]
  ring

lemma push_inverse {X A : Type} (x0 : X) (c : HigherCycle Unit A) :
    piPush (iPush x0 c) = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m,u,a⟩
    cases u
    simp [iPush, piPush, ih]

lemma push_equiv {K X A : Type} [Field K] (x0 : X)
    (hc : StronglyA1Connected K X) (c : HigherCycle X A) :
    HigherChowEquiv K c (iPush x0 (piPush c)) := by
  induction c with
  | nil => exact HigherChowEquiv.refl _
  | cons p rest ih =>
    rcases p with ⟨m,x,a⟩
    obtain ⟨u, hu0, hu1⟩ := hc x x0
    change HigherChowEquiv K ((m,x,a)::rest) ((m,x0,a)::iPush x0 (piPush rest))
    exact HigherChowEquiv.trans
      (HigherChowEquiv.starrBoundary m x x0 a rest u hu0 hu1)
      (HigherChowEquiv.cons_congr _ ih)

lemma push_preserve {K X A : Type} [Field K] {c1 c2 : HigherCycle X A}
    (h : HigherChowEquiv K c1 c2) : piPush c1 = piPush c2 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | starrBoundary => rfl
  | cons_congr p _ ih =>
    rcases p with ⟨m,x,a⟩
    simp [piPush, ih]

end OMA.P_mo_283962

open OMA.P_mo_283962

theorem OMA.solution : type_of% @OMA.S_mo_283962.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n a ha
    obtain ⟨hs, hnz⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [curve_sum, hs]
    · intro t1 t2 h
      rw [curve_n, curve_n] at h
      exact mul_left_cancel₀ (hnz _) h
    · intro t j hj
      simpa [starrCurve, hj] using hnz ⟨j.val, by omega⟩
    · intro t
      rw [curve_n]
      simp [mul_eq_zero, hnz]
    · intro t
      rw [curve_last]
      rw [mul_eq_zero, or_iff_right (hnz _), sub_eq_zero]
      exact eq_comm
    · funext j
      by_cases hj : j.val < n
      · simp [starrCurve, faceEmbedN, hj]
      · by_cases he : j.val = n <;> simp [starrCurve, faceEmbedN, hj, he]
    · funext j
      by_cases hj : j.val < n
      · have hj' : j.val < n+1 := by omega
        simp [starrCurve, faceEmbedLast, hj, hj']
      · by_cases he : j.val = n
        · have hj' : j.val < n+1 := by omega
          simp [starrCurve, faceEmbedLast, hj, he, hj']
        · have hj' : ¬ j.val < n+1 := by omega
          simp [starrCurve, faceEmbedLast, hj, he, hj']
    · unfold altSign
      split_ifs <;> omega
  · intro K _ X A x0 hc
    refine ⟨push_inverse x0, push_equiv x0 hc, ?_, ?_⟩
    · intro c1 c2 h
      exact push_preserve h
    · intro c h
      have he := push_equiv x0 hc c
      rw [h] at he
      exact he
  · intro n degs
    unfold ciAntiKDeg
    omega
