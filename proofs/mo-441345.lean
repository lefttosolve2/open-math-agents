import OMAStatements.S_mo_441345
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.BigOperators.Group.List.Basic

open OMA.S_mo_441345

theorem OMA.solution : type_of% @OMA.S_mo_441345.main := by
  intro G hG p
  constructor
  · rintro ⟨hAssoc, hDiv⟩
    let _ : Mul G := ⟨fun x y => p [x, y]⟩
    have assoc (x y z : G) : x * y * z = x * (y * z) :=
      (hAssoc [] [x, y] [z] (by simp)).symm.trans (hAssoc [x] [y, z] [] (by simp))
    have divLeft (x t : G) : ∃! y, x * y = t := hDiv [x] [] t (by simp)
    have divRight (x t : G) : ∃! y, y * x = t := hDiv [] [x] t (by simp)
    have cancelLeft (x : G) : Function.Injective (fun y => x * y) := by
      intro y z h
      obtain ⟨_, _, unique⟩ := divLeft x (x * z)
      exact (unique y h).trans (unique z rfl).symm
    let a := Classical.choice hG
    let _ : One G := ⟨Classical.choose (divLeft a a)⟩
    have ha : a * (1 : G) = a := (Classical.choose_spec (divLeft a a)).1
    have oneMul (x : G) : 1 * x = x := cancelLeft a (by
      change a * (1 * x) = a * x
      rw [← assoc, ha])
    let _ : Inv G := ⟨fun x => Classical.choose (divRight x 1)⟩
    have invMul (x : G) : x⁻¹ * x = 1 := (Classical.choose_spec (divRight x 1)).1
    let group : Group G := Group.ofLeftAxioms assoc oneMul invMul
    refine ⟨group, ?_⟩
    let _ : Group G := group
    have singleton (x : G) : p [x] = x := by
      have h : x * a = p [x] * a := hAssoc [] [x] [a] (by simp)
      exact (mul_right_cancel h).symm
    intro xs hxs
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      by_cases hs : xs = []
      · subst xs
        simpa using singleton x
      · calc
          p (x :: xs) = p [x, p xs] := by simpa using hAssoc [x] xs [] hs
          _ = x * xs.prod := by
            change x * p xs = x * xs.prod
            rw [ih hs]
          _ = (x :: xs).prod := List.prod_cons.symm
  · rintro ⟨group, hp⟩
    let _ : Group G := group
    constructor
    · intro l b r hb
      have h₁ : l ++ b ++ r ≠ [] := by simp [hb]
      rw [hp _ h₁, hp _ (by simp), hp _ hb]
      simp [List.prod_append]
    · intro l r t _
      let x := l.prod⁻¹ * t * r.prod⁻¹
      have split (y : G) : p (l ++ y :: r) = l.prod * y * r.prod := by
        rw [hp _ (by simp), List.prod_append, List.prod_cons, mul_assoc]
      refine ⟨x, ?_, ?_⟩
      · change p (l ++ x :: r) = t
        rw [split]
        simp [x, mul_assoc]
      · intro y hy
        change p (l ++ y :: r) = t at hy
        rw [split] at hy
        apply mul_left_cancel (a := l.prod)
        apply mul_right_cancel (b := r.prod)
        rw [hy]
        simp [x, mul_assoc]
