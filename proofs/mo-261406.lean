import OMAStatements.S_mo_261406
import Mathlib

open OMA.S_mo_261406

lemma pair_root (k : ℤ) : pair (root k) (root k) = 2 := by
  simp [pair, root]

lemma pair_reflect (k : ℤ) (x y : V) :
    pair (reflect k x) (reflect k y) = pair x y := by
  simp [pair, reflect, root]
  ring

lemma reflect_invol (k : ℤ) (x : V) : reflect k (reflect k x) = x := by
  have h : pair (root k) (root k) = 2 := pair_root k
  funext i
  simp only [reflect]
  simp [V, pair, root, reflect] at *
  ring

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  constructor
  · intro a b hab
    have h := congrFun hab 2
    simp [root] at h
    exact h
  constructor
  · exact pair_root
  constructor
  · exact pair_reflect
  · exact reflect_invol
