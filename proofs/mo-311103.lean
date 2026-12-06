import OMAStatements.S_mo_311103
import Mathlib

/-!
The Galois group acts on the roots X of T^2 + 1 by permutation, and on H = X -> ZMod 2 by
precomposition with the inverse permutation. Primitive idempotents of H are exactly the
indicator functions delta x. Over F_3 the roots are i and -i, and Frobenius swaps them.
-/

open OMA.S_mo_311103 in
theorem OMA.solution : type_of% @OMA.S_mo_311103.main := by
  have hX : ∀ (g : K ≃ₐ[ZMod 3] K) (x : X), (g x.val) ^ 2 = -1 := by
    intro g x
    rw [← map_pow, x.property, map_neg, map_one]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (K ≃ₐ[ZMod 3] K) →* (H ≃+* H),
      ∀ g f (x : X), ρ g f x = f ⟨g.symm x.val, hX g.symm x⟩ :=
    ⟨{ toFun := fun g =>
          { toFun := fun f x => f ⟨g.symm x.val, hX g.symm x⟩
            invFun := fun f x => f ⟨g x.val, hX g x⟩
            left_inv := fun f => funext fun x => congrArg f (Subtype.ext (g.symm_apply_apply x.val))
            right_inv := fun f => funext fun x =>
              congrArg f (Subtype.ext (g.apply_symm_apply x.val))
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl }
       map_one' := by
         refine RingEquiv.ext fun f => funext fun x => ?_
         exact congrArg f (Subtype.ext rfl)
       map_mul' := fun g h => by
         refine RingEquiv.ext fun f => funext fun x => ?_
         change f ⟨(g * h).symm x.val, _⟩ = f ⟨h.symm (g.symm x.val), _⟩
         refine congrArg f (Subtype.ext ?_)
         change (g * h).symm x.val = h.symm (g.symm x.val)
         rw [AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply,
           AlgEquiv.apply_symm_apply] }, fun _ _ _ => rfl⟩
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hmul : ∀ a : ZMod 2, a * a = a := by decide
  have hdx : ∀ x, delta x x = 1 := by
    intro x
    simp [OMA.S_mo_311103.delta]
  have hdy : ∀ x y, y ≠ x → delta x y = 0 := by
    intro x y h
    simp [OMA.S_mo_311103.delta, h]
  refine ⟨ρ, fun g f x => ?_, fun e => ?_, ?_⟩
  · rw [hρ]
    exact congrArg f (Subtype.ext (g.symm_apply_apply x.val))
  · constructor
    · intro hp
      obtain ⟨-, hne, hmin⟩ := hp
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
      have hx1 : e x = 1 := (h2 (e x)).resolve_left hx
      have hfe : delta x * e = delta x := by
        funext y
        by_cases hy : y = x
        · subst hy
          simp [hdx, hx1]
        · simp [hdy x y hy]
      have hd : delta x = e := by
        rcases hmin (delta x) (funext fun _ => hmul _) hfe with h | h
        · exact absurd (congrFun h x) (by rw [hdx]; exact one_ne_zero)
        · exact h
      refine ⟨x, hd, fun x' hx' => ?_⟩
      by_contra hne'
      have := congrFun (hx'.trans hd.symm) x
      rw [hdx x, hdy x' x (Ne.symm hne')] at this
      exact zero_ne_one this
    · rintro ⟨x, rfl, -⟩
      unfold Primitive
      refine ⟨funext fun _ => hmul _, fun h => one_ne_zero ((hdx x).symm.trans (congrFun h x)),
        fun f _ hfe => ?_⟩
      have hz : ∀ y, y ≠ x → f y = 0 := fun y hy => by
        have := congrFun hfe y
        rw [Pi.mul_apply, hdy x y hy, mul_zero] at this
        exact this.symm
      rcases h2 (f x) with h | h
      · left
        funext y
        by_cases hy : y = x
        · subst hy
          exact h
        · exact hz y hy
      · right
        funext y
        by_cases hy : y = x
        · subst hy
          rw [hdx]
          exact h
        · rw [hdy x y hy]
          exact hz y hy
  · obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
    have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hi
      exact one_ne_zero (neg_eq_zero.mp hi.symm)
    have hne : i ≠ -i := fun heq => hi0 (by linear_combination (2 : K) * heq - i * h3)
    obtain ⟨x, hxv⟩ : ∃ x : X, x.val = i := ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨y, hyv⟩ : ∃ y : X, y.val = -i := ⟨⟨-i, by rw [neg_sq, hi]⟩, rfl⟩
    have hxy : x ≠ y := fun h => hne (hxv.symm.trans ((congrArg Subtype.val h).trans hyv))
    have hall : ∀ z : X, z = x ∨ z = y := by
      intro z
      have hz : (z.val - i) * (z.val + i) = 0 := by linear_combination z.property - hi
      rcases mul_eq_zero.mp hz with h | h
      · left
        exact Subtype.ext ((sub_eq_zero.mp h).trans hxv.symm)
      · right
        exact Subtype.ext ((eq_neg_of_add_eq_zero_left h).trans hyv.symm)
    have hg : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K) i = -i := by
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
      show i ^ 3 = -i
      rw [pow_succ, hi, neg_one_mul]
    refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K, x, y, hxy, hall, ?_⟩
    funext z
    rw [hρ]
    rcases hall z with h | h
    · rw [h, hdy y x hxy]
      apply hdy
      intro h'
      have h4 : (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K).symm i = i := by
        rw [← hxv]
        exact congrArg Subtype.val h'
      have h5 := (AlgEquiv.symm_apply_eq _).mp h4
      exact hne (h5.trans hg)
    · rw [h, hdx y]
      have hs : (⟨(FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K).symm y.val,
          hX (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K).symm y⟩ : X) = x :=
        Subtype.ext (show (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K).symm y.val = x.val by
          rw [hxv, hyv, AlgEquiv.symm_apply_eq, hg])
      rw [hs, hdx]
