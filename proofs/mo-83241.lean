import OMAStatements.S_mo_83241
import Mathlib

namespace OMA.P83241

open OMA.S_mo_83241

theorem frob {k R : Type} [Field k] [CommRing R] [Algebra k R] (p : ℕ) [Fact p.Prime]
    [CharP k p] (a b : R) : (a + b) ^ p = a ^ p + b ^ p ∧ (a - b) ^ p = a ^ p - b ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · haveI := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact ⟨add_pow_char .., sub_pow_char ..⟩

def points (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    PointsEquiv k p where
  equiv R _ _ :=
    { toFun := fun x => ⟨1 + x.1, by
        rw [(frob (k := k) p 1 x.1).1, one_pow, x.2, add_zero]⟩
      invFun := fun y => ⟨y.1 - 1, by
        rw [(frob (k := k) p y.1 1).2, one_pow, y.2, sub_self]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  natural _ _ _ _ _ _ _ _ := by simp

noncomputable def lift (B : Type) [CommRing B] [Algebra (ZMod 2) B] (w : B) (hw : w * w = 0) :
    DualNumber (ZMod 2) →ₐ[ZMod 2] B :=
  DualNumber.lift ⟨(Algebra.ofId _ _, w), hw, fun _ => Commute.all _ _⟩

theorem noLaw : ¬ ∃ E : PointsEquiv (ZMod 2) 2, RespectsLaw E := by
  rintro ⟨E, hE⟩
  have hε : (DualNumber.eps : DualNumber (ZMod 2)) ^ 2 = 0 := by rw [sq, DualNumber.eps_mul_eps]
  set e := (E.equiv (DualNumber (ZMod 2)) ⟨DualNumber.eps, hε⟩).val with he
  have he2 : e ^ 2 = 1 := (E.equiv (DualNumber (ZMod 2)) ⟨_, hε⟩).property
  have hfst : e.fst = 1 := by
    have := congrArg TrivSqZeroExt.fst he2
    rw [sq, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at this
    exact (by decide : ∀ a : ZMod 2, a * a = 1 → a = 1) _ this
  have nat : ∀ (B : Type) [CommRing B] [Algebra (ZMod 2) B] (w : B) (hw : w ^ 2 = 0),
      (E.equiv B ⟨w, hw⟩).val = 1 + algebraMap (ZMod 2) B e.snd * w := by
    intro B _ _ w hw
    let f := lift B w (by simpa only [sq] using hw)
    have h1 := E.natural _ B f ⟨DualNumber.eps, hε⟩
    have h2 : (E.equiv B ⟨w, hw⟩).val =
        (E.equiv B ⟨f DualNumber.eps, by
          rw [← map_pow, hε, map_zero]⟩).val := by
      congr 2
      simp [f, lift]
    rw [h2, ← h1]
    simp only [f, lift, DualNumber.lift_apply_apply, ← he, hfst, map_one]
    rfl
  by_cases hb : e.snd = 0
  · have h0 := nat (DualNumber (ZMod 2)) 0 (by simp)
    have h1 := nat (DualNumber (ZMod 2)) DualNumber.eps hε
    rw [hb, map_zero, zero_mul, add_zero] at h1
    simp only [mul_zero, add_zero] at h0
    have h := (E.equiv _).injective (Subtype.ext (h0.trans h1.symm))
    simpa using congrArg (fun z => TrivSqZeroExt.snd z.val) h
  · have hb1 : e.snd = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hb
    let x : DualNumber (DualNumber (ZMod 2)) := TrivSqZeroExt.inl DualNumber.eps
    let y : DualNumber (DualNumber (ZMod 2)) := DualNumber.eps
    have hx : x ^ 2 = 0 := by
      simp only [x, sq, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]
    have hy : y ^ 2 = 0 := by simp [y, sq, DualNumber.eps_mul_eps]
    have h2 : (2 : DualNumber (DualNumber (ZMod 2))) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (algebraMap (ZMod 2) (DualNumber (DualNumber (ZMod 2))))
          (show (2 : ZMod 2) = 0 by decide)
    have hz : (x + y) ^ 2 = 0 := by
      have h : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      simp [h, hx, hy, h2]
    have hlaw := hE _ ⟨x, hx⟩ ⟨y, hy⟩ ⟨x + y, hz⟩ rfl
    rw [nat, nat, nat, hb1, map_one, one_mul, one_mul, one_mul] at hlaw
    have hxy : x * y = 0 := by linear_combination -hlaw
    simpa [x, y] using congrArg (fun z => TrivSqZeroExt.snd (TrivSqZeroExt.snd z)) hxy

end OMA.P83241

open OMA.P83241 in
theorem OMA.solution : type_of% @OMA.S_mo_83241.main :=
  ⟨fun k _ p _ _ => ⟨points k p⟩, noLaw⟩
