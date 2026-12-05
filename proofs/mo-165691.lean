import OMAStatements.S_mo_165691
import Mathlib

open OMA.S_mo_165691

theorem OMA.solution : type_of% @OMA.S_mo_165691.main := by
  classical
  intro k ι M _ _ _ action comm act
  let H (i : ι) : (List ι →₀ M) →+ (List ι →₀ M) := prepend i
  let T (i : ι) : (List ι →₀ M) →+ (List ι →₀ M) := Finsupp.mapRange.addMonoidHom (act i)
  have hh (i) (w) (m) : H i (Finsupp.single w m) = Finsupp.single (i :: w) m := by simp [H, prepend, Finsupp.embDomain_single]
  have tt (i) (w) (m) : T i (Finsupp.single w m) = Finsupp.single w (act i m) := by simp [T]
  let d (w : List ι) : M →+ (List ι →₀ M) := List.recOn w 0 (fun i w dw => (Finsupp.singleAddHom w).comp (act i) - (H i).comp dw)
  have hd (w) (m) : d w m = differential act w m := by
    induction w with
    | nil => rfl
    | cons i w ih => change Finsupp.single w (act i m) - H i (d w m) = _; rw [ih]; rfl
  let D := Finsupp.liftAddHom d
  have ds (w) (m) : D (Finsupp.single w m) = d w m := by simp [D]
  have recd (i) (w) (m) : d (i :: w) m = Finsupp.single w (act i m) - H i (d w m) := rfl
  have hdH (i) (z) : D (H i z) + H i (D z) = T i z := by
    induction z using Finsupp.induction with
    | zero => simp
    | single_add w m z _ _ ih => simp only [map_add, hh, ds, tt, recd]; abel_nf; rw [ih]
  have dt (i) (w) (m) : d w (act i m) = T i (d w m) := by
    have ht (j) (z) : H j (T i z) = T i (H j z) := by
      induction z using Finsupp.induction with
      | zero => simp
      | single_add w m z _ _ ih => simp [map_add, hh, tt, ih]
    have hc (j) (x) : act j (act i x) = act i (act j x) := comm j i x
    induction w with
    | nil => simp [d]
    | cons j w ih => simp only [recd, map_sub, tt, ← ht, ← ih, hc]
  refine ⟨D, fun w m => (ds w m).trans (hd w m), ?_, ?_, hdH⟩
  · let P (p : List ι) : (List ι →₀ M) →+ (List ι →₀ M) := List.recOn p (AddMonoidHom.id _) (fun i _ f => (H i).comp f)
    have ps (p w) (m) : P p (Finsupp.single w m) = Finsupp.single (p ++ w) m := by
      induction p with
      | nil => rfl
      | cons i p ih => change H i (P p _) = _; rw [ih, hh]; rfl
    have pa (p) (j) (z) : P (p ++ [j]) z = P p (H j z) := by
      induction p with
      | nil => rfl
      | cons i p ih => change H i (P (p ++ [j]) z) = H i (P p (H j z)); rw [ih]
    let b := fun (_ _ : ι) => (0 : ι →₀ k)
    have face (j s p m) : lodayFace b act j s p m = Finsupp.single (p ++ s) (act j m) := by
      induction p with
      | nil => rfl
      | cons i p ih => simp only [lodayFace, ih, b, Finsupp.sum_zero_index, add_zero]; exact hh i _ _
    have bound (w p m) : lodayBoundary b act p w m = P p (d w m) := by
      induction w generalizing p with
      | nil => simp [lodayBoundary, d]
      | cons j w ih => rw [lodayBoundary, face, ih, recd, map_sub, ps, pa]
    intro w m
    exact (ds w m).trans (bound w [] m).symm
  · have dd (w) (m) : D (d w m) = 0 := by
      induction w with
      | nil => simp [d]
      | cons i w ih =>
        have h := hdH i (d w m)
        rw [ih, map_zero, add_zero] at h
        rw [recd, map_sub, ds, dt, h, sub_self]
    intro z
    induction z using Finsupp.induction with
    | zero => simp
    | single_add w m z _ _ ih => simp [map_add, ds, dd, ih]
