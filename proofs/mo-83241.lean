import OMAStatements.S_mo_83241
import Mathlib

/-!
Part 1: x ↦ 1 + x, with inverse y ↦ y - 1, since (a + b) ^ p = a ^ p + b ^ p in every k-algebra
(trivial algebras aside, such an algebra has characteristic p).
Part 2: a law-respecting E sends 0 to 1, hence on the dual numbers D over ZMod 2 it sends ε to 1 + ε;
by naturality along D → R, ε ↦ x, it sends every x with x ^ 2 = 0 to 1 + x. The law then forces
x * y = 0 whenever x ^ 2 = y ^ 2 = 0, false for x = inl ε, y = ε in the dual numbers over D.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83241.main := by
  refine ⟨?_, ?_⟩
  · intro k _ p _ _
    have key : ∀ (R : Type) [CommRing R] [Algebra k R] (a b : R), (a + b) ^ p = a ^ p + b ^ p := by
      intro R _ _ a b
      rcases subsingleton_or_nontrivial R with h | h
      · exact Subsingleton.elim _ _
      · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
        exact add_pow_char a b p
    refine ⟨{ equiv := fun R _ _ =>
                { toFun := fun x => ⟨1 + x.val, by rw [key, one_pow, x.property, add_zero]⟩
                  invFun := fun y => ⟨y.val - 1, by
                    have h := key R (y.val - 1) 1
                    rw [sub_add_cancel, one_pow, y.property] at h
                    linear_combination -h⟩
                  left_inv := fun x => Subtype.ext (by show 1 + x.val - 1 = x.val; ring)
                  right_inv := fun y => Subtype.ext (by show 1 + (y.val - 1) = y.val; ring) }
              natural := ?_ }⟩
    intro R S _ _ _ _ f x
    show f (1 + x.val) = 1 + f x.val
    rw [map_add, map_one]
  · rintro ⟨E, hE⟩
    have one : ∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R],
        (E.equiv R ⟨0, zero_pow two_ne_zero⟩).val = 1 := by
      intro R _ _
      have h1 := hE R ⟨0, zero_pow two_ne_zero⟩ ⟨0, zero_pow two_ne_zero⟩ ⟨0, zero_pow two_ne_zero⟩
        (add_zero (0 : R)).symm
      have h2 := (E.equiv R ⟨0, zero_pow two_ne_zero⟩).property
      linear_combination h1 + h2
    have hε : (DualNumber.eps : DualNumber (ZMod 2)) ^ 2 = 0 := by
      rw [pow_two, DualNumber.eps_mul_eps]
    have hu2 := (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, hε⟩).property
    have hfst : (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, hε⟩).val.fst = 1 := by
      have h := congrArg TrivSqZeroExt.fst hu2
      rw [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_one] at h
      have k2 : ∀ a : ZMod 2, a ^ 2 = 1 → a = 1 := by decide
      exact k2 _ h
    have hsnd : (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, hε⟩).val.snd = 1 := by
      have h5 : (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, hε⟩).val.snd ≠ 0 := by
        intro h
        have h3 : E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, hε⟩ =
            E.equiv (DualNumber (ZMod 2)) ⟨0, zero_pow two_ne_zero⟩ := by
          apply Subtype.ext
          rw [one]
          exact TrivSqZeroExt.ext hfst h
        have h4 := congrArg (fun w : OMA.S_mo_83241.Alpha 2 (DualNumber (ZMod 2)) => w.val.snd)
          ((E.equiv (DualNumber (ZMod 2))).injective h3)
        change (DualNumber.eps : DualNumber (ZMod 2)).snd = (0 : DualNumber (ZMod 2)).snd at h4
        rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h4
        exact one_ne_zero h4
      have k2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact k2 _ h5
    have val : ∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R] (x : R) (hx : x ^ 2 = 0),
        (E.equiv R ⟨x, hx⟩).val = 1 + x := by
      intro R _ _ x hx
      obtain ⟨φ, hφε, hφ⟩ : ∃ φ : DualNumber (ZMod 2) →ₐ[ZMod 2] R, φ DualNumber.eps = x ∧
          ∀ w : DualNumber (ZMod 2),
            φ w = algebraMap (ZMod 2) R w.fst + algebraMap (ZMod 2) R w.snd * x :=
        ⟨DualNumber.lift ⟨(Algebra.ofId (ZMod 2) R, x), (pow_two x).symm.trans hx,
            fun _ => Commute.all _ _⟩,
          DualNumber.lift_apply_eps _, fun w => DualNumber.lift_apply_apply _ w⟩
      have cong : ∀ s t : OMA.S_mo_83241.Alpha 2 R, s.val = t.val →
          (E.equiv R s).val = (E.equiv R t).val := by
        intro s t h
        rw [Subtype.ext h]
      have hnat := E.natural (DualNumber (ZMod 2)) R φ ⟨DualNumber.eps, hε⟩
      have h6 : (E.equiv R ⟨x, hx⟩).val =
          (E.equiv R ⟨φ DualNumber.eps, by rw [hφε]; exact hx⟩).val := cong _ _ hφε.symm
      rw [h6, ← hnat, hφ, hfst, hsnd, map_one, one_mul]
    have law : ∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R] (x y : R), x ^ 2 = 0 → y ^ 2 = 0 →
        x * y = 0 := by
      intro R _ _ x y hx hy
      have h2 : (2 : R) = 0 := by
        have h := map_add (algebraMap (ZMod 2) R) 1 1
        rw [show (1 : ZMod 2) + 1 = 0 by decide, map_zero, map_one] at h
        rw [← one_add_one_eq_two]
        exact h.symm
      have hxy : (x + y) ^ 2 = 0 := by linear_combination hx + hy + (x * y) * h2
      have hl := hE R ⟨x, hx⟩ ⟨y, hy⟩ ⟨x + y, hxy⟩ rfl
      rw [val R (x + y) hxy, val R x hx, val R y hy] at hl
      linear_combination -hl
    have hx0 : (TrivSqZeroExt.inl DualNumber.eps : DualNumber (DualNumber (ZMod 2))) ^ 2 = 0 := by
      rw [pow_two, TrivSqZeroExt.inl_mul_inl, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]
    have hy0 : (DualNumber.eps : DualNumber (DualNumber (ZMod 2))) ^ 2 = 0 := by
      rw [pow_two, DualNumber.eps_mul_eps]
    have h7 := congrArg TrivSqZeroExt.snd (law (DualNumber (DualNumber (ZMod 2))) _ _ hx0 hy0)
    rw [DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.snd_eps,
      DualNumber.fst_eps, mul_one, mul_zero, add_zero, TrivSqZeroExt.snd_zero] at h7
    have h8 := congrArg TrivSqZeroExt.snd h7
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h8
    exact one_ne_zero h8
