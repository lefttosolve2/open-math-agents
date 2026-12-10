import OMAStatements.S_mo_444289
import Mathlib

open OMA.S_mo_444289

theorem push_zero' {B : Type} (x : B) : push x (0 : Chains B) = 0 := by
  simp [push]

theorem push_single' {B : Type} (x : B) (w : List B) (c : ℚ) :
    push x (Finsupp.single w c) = Finsupp.single (x :: w) c := by
  simp [push]

theorem OMA.solution : type_of% @OMA.S_mo_444289.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n j hnj v hv _
    refine ⟨0, ?_, ?_⟩
    · intro w hw; simp at hw
    · have hv0 : v = 0 := by
        rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨h1, h2⟩ := hv w hw
        apply hnj
        rw [← h1, ← h2]
        simp
      rw [hv0]; simp [bd]
  · intro hK
    have hw2 : bdWord cubic [false, true] = 0 := by
      simp [bdWord, cubic, push_zero']
    obtain ⟨u, hu, hbu⟩ := hK 2 3 (by norm_num) (Finsupp.single [false, true] 1)
      (by
        intro w hw
        rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
        subst hw
        simp [degree])
      (by simp [bd, hw2])
    have hsupp : ∀ w ∈ u.support, w = [false, false, false] := by
      intro w hw
      obtain ⟨hl, hs⟩ := hu w hw
      match w, hl, hs with
      | [a, b, c], _, hs =>
        revert hs
        cases a <;> cases b <;> cases c <;> decide
    have hbd : bd cubic u = u [false, false, false] • bdWord cubic [false, false, false] := by
      unfold bd
      rw [Finsupp.sum_of_support_subset u (s := {[false, false, false]})
        (by intro w hw; simp [hsupp w hw]) _ (by intros; simp)]
      simp
    have hw3 : bdWord cubic [false, false, false] =
        Finsupp.single [true, false] 1 - Finsupp.single [false, true] 1 := by
      simp [bdWord, cubic, push_zero', push_single']
    rw [hbd, hw3] at hbu
    have e1 := congrArg (fun f => f [true, false]) hbu
    have e2 := congrArg (fun f => f [false, true]) hbu
    simp [Finsupp.single_apply] at e1 e2
    rw [e1] at e2
    norm_num at e2
  · intro B m d hm hK
    have : gr m d = m := by
      funext x y
      unfold gr
      cases h : m x y with
      | none => simp
      | some z => simp [hm x y z h]
    rw [this] at hK
    exact hK
