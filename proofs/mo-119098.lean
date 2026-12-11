import OMAStatements.S_mo_119098
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_119098
open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_119098.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S A B _ _ _ _ C D P Q f h U
    let liftRegular : R⁰ → S⁰ := fun b => ⟨f b.val, h.regular b⟩
    have hl (b d : R⁰) : liftRegular (b * d) = liftRegular b * liftRegular d := by
      apply Subtype.ext
      exact map_mul f _ _
    let Q' : Representation C B :=
      { u := Q.u ∘ f
        s := Q.s ∘ liftRegular
        p := Q.p ∘ h.subsets
        unitaries := fun a => Q.unitaries (f a)
        isometries := fun b => Q.isometries (liftRegular b)
        selfAdjoint := fun X => Q.selfAdjoint (h.subsets X)
        affine_mul := fun a c b d => by
          simp only [Function.comp_apply, hl, map_add, map_mul]
          exact Q.affine_mul (f a) (f c) (liftRegular b) (liftRegular d)
        covariance := fun a b X => by
          simp only [Function.comp_apply, h.affine]
          exact Q.covariance (f a) (liftRegular b) (h.subsets X)
        whole := by simp only [Function.comp_apply, h.whole, Q.whole]
        inter := fun X Y => by simp only [Function.comp_apply, h.inter, Q.inter]
        union := fun X Y hXY => by
          simp only [Function.comp_apply, h.union]
          exact Q.union _ _ (h.disjoint X Y hXY) }
    exact U B Q'
  · intro R A _ _ C P
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro R S T A B L _ _ _ _ _ _ C D E P Q V f g h k F K hF hK
    obtain ⟨huF, hsF, hpF⟩ := hF
    obtain ⟨huK, hsK, hpK⟩ := hK
    exact ⟨fun a => (congrArg K (huF a)).trans (huK (f a)),
      fun b => (congrArg K (hsF b)).trans (hsK ⟨f b.val, h.regular b⟩),
      fun X => (congrArg K (hpF X)).trans (hpK (h.subsets X))⟩
  · intro A B _ _ _ C D P Q
    rintro ⟨H, hu, hs⟩
    let two : ℤ⁰ := ⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    let twoQ : ℚ⁰ := ⟨2, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩
    have hs2 : H (P.s two) = Q.s twoQ := by
      apply (hs two twoQ.property)
    let E := C.act 0 two C.whole
    let O := C.act 1 two C.whole
    have hd : Disjoint E.val O.val := by
      rw [Set.disjoint_left]
      rintro z ⟨m, _, hm⟩ ⟨n, _, hn⟩
      change 0 + 2 * m = z at hm
      change 1 + 2 * n = z at hn
      omega
    have hEO : C.union E O = C.whole := by
      apply Subtype.ext
      apply Set.eq_univ_of_forall
      intro z
      change z ∈ affine 0 2 Set.univ ∪ affine 1 2 Set.univ
      rcases Int.emod_two_eq_zero_or_one z with h | h
      · exact Or.inl ⟨z / 2, Set.mem_univ _, by change 0 + 2 * (z / 2) = z; omega⟩
      · exact Or.inr ⟨z / 2, Set.mem_univ _, by change 1 + 2 * (z / 2) = z; omega⟩
    have full (a : ℚ) : D.act a twoQ D.whole = D.whole := by
      apply Subtype.ext
      apply Set.eq_univ_of_forall
      intro z
      exact ⟨(z - a) / 2, Set.mem_univ _, by
        change a + 2 * ((z - a) / 2) = z
        ring⟩
    have hmap (a : ℤ) : H (P.p (C.act a two C.whole)) = 1 := by
      rw [← P.covariance, P.whole, map_mul, map_mul, map_mul, map_star, map_mul,
        map_one, hu a, hs2, ← Q.whole, Q.covariance, full, Q.whole]
    have hsum := P.union E O hd
    rw [hEO, P.whole] at hsum
    have eq := congrArg H hsum
    rw [map_one, map_add, hmap 0, hmap 1] at eq
    have hcancel : (1 : B) + 1 = 1 + 0 := eq.symm.trans (add_zero 1).symm
    exact one_ne_zero (add_left_cancel hcancel)
