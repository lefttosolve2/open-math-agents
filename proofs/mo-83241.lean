import OMAStatements.S_mo_83241

open OMA.S_mo_83241

namespace OMA.S_mo_83241

lemma frob_add {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type) [CommRing R] [Algebra k R] (a b : R) : (a + b) ^ p = a ^ p + b ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact add_pow_char a b p

lemma frob_sub {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type) [CommRing R] [Algebra k R] (a b : R) : (a - b) ^ p = a ^ p - b ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact sub_pow_char a b

def theEquiv (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : PointsEquiv k p where
  equiv R _ _ :=
    { toFun := fun x => ⟨x.val + 1, by rw [frob_add (k := k) p, x.property, one_pow, zero_add]⟩
      invFun := fun y => ⟨y.val - 1, by rw [frob_sub (k := k) p, y.property, one_pow, sub_self]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  natural R S _ _ _ _ f x := by simp

abbrev D := DualNumber (ZMod 2)
abbrev RR := DualNumber D

example : CommRing RR := inferInstance

def i1 : D →ₐ[ZMod 2] RR := TrivSqZeroExt.inlAlgHom (ZMod 2) D D

def i2 : D →ₐ[ZMod 2] RR := DualNumber.lift ⟨(Algebra.ofId (ZMod 2) RR, DualNumber.eps),
  DualNumber.eps_mul_eps, fun _ => DualNumber.commute_eps_left _⟩

def phi : D →ₐ[ZMod 2] RR := DualNumber.lift ⟨(Algebra.ofId (ZMod 2) RR,
  TrivSqZeroExt.inl DualNumber.eps + DualNumber.eps), by
    have h2 : (2 : RR) = 0 := by
      rw [← map_ofNat (algebraMap (ZMod 2) RR) 2]
      rw [show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
    dsimp only
    rw [add_mul, mul_add, mul_add, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_mul_inl,
      DualNumber.eps_mul_eps, add_zero, (DualNumber.commute_eps_left (TrivSqZeroExt.inl DualNumber.eps : RR)).eq]
    rw [TrivSqZeroExt.inl_zero, zero_add, ← two_mul, h2, zero_mul], fun c => by
      dsimp only
      rw [Algebra.ofId_apply]
      exact Algebra.commute_algebraMap_right _ _⟩

end OMA.S_mo_83241

theorem OMA.solution : type_of% @OMA.S_mo_83241.main := by
  refine ⟨fun k _ p _ _ => ⟨theEquiv k p⟩, ?_⟩
  rintro ⟨E, hE⟩
  have hδ : (DualNumber.eps : D) ^ 2 = 0 := by rw [pow_two, DualNumber.eps_mul_eps]
  set w : D := (E.equiv D ⟨DualNumber.eps, hδ⟩).val with hw
  have n1 := E.natural D RR i1 ⟨DualNumber.eps, hδ⟩
  have n2 := E.natural D RR i2 ⟨DualNumber.eps, hδ⟩
  have n3 := E.natural D RR phi ⟨DualNumber.eps, hδ⟩
  have law := hE RR ⟨i1 DualNumber.eps, by rw [← map_pow, hδ, map_zero]⟩
    ⟨i2 DualNumber.eps, by rw [← map_pow, hδ, map_zero]⟩
    ⟨phi DualNumber.eps, by rw [← map_pow, hδ, map_zero]⟩ (by
      simp only [i1, i2, phi, DualNumber.lift_apply_eps]
      rfl)
  rw [← n1, ← n2, ← n3] at law
  rw [← hw] at law
  have key : (w.snd * w.snd : ZMod 2) = 0 := by
    have := congrArg (fun r : RR => r.snd.snd) law
    simp only [i1, i2, phi, DualNumber.lift_apply_apply, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl', Algebra.algebraMap_self, RingHom.id_apply,
      TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl,
      DualNumber.fst_eps, DualNumber.snd_eps, smul_eq_mul, op_smul_eq_mul, TrivSqZeroExt.fst_zero,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
    exact this.symm
  have hb : w.snd = 0 := mul_self_eq_zero.mp key
  have hw2 : w ^ 2 = 1 := (E.equiv D ⟨DualNumber.eps, hδ⟩).property
  have ha : w.fst = 1 := by
    have h := congrArg TrivSqZeroExt.fst hw2
    rw [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_one] at h
    revert h
    generalize w.fst = a
    revert a
    decide
  have hw1 : w = 1 := TrivSqZeroExt.ext ha hb
  have h0 : (0 : D) ^ 2 = 0 := by rw [pow_two, zero_mul]
  have l0 := hE D ⟨0, h0⟩ ⟨0, h0⟩ ⟨0, h0⟩ (by simp)
  have e0 := (E.equiv D ⟨0, h0⟩).property
  have he0 : (E.equiv D ⟨0, h0⟩).val = 1 := by
    rw [pow_two, ← l0] at e0
    exact e0
  have heq : E.equiv D ⟨DualNumber.eps, hδ⟩ = E.equiv D ⟨0, h0⟩ :=
    Subtype.ext (by rw [he0, ← hw, hw1])
  have := congrArg Subtype.val ((E.equiv D).injective heq)
  have := congrArg TrivSqZeroExt.snd this
  simp at this
