import OMAStatements.S_arxiv_2111_13398
import Mathlib

/-!
Two computations suffice. Multiplication by 0 has kernel ℤ and multiplication by 2 has image
2ℤ, so the reduction mod 2 identifies the quotient with ZMod 2. Multiplication by 2 has
trivial kernel, so the quotient is trivial, like ZMod 1. The sign of conjugation reduces
every case to one of these two.
-/

open OMA.S_arxiv_2111_13398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have hA : periodicHomologyIs 2 0 2 := by
    let K := (AddMonoidHom.mulLeft (0 : ℤ)).ker
    let φ : K →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp K.subtype
    have hφ : Function.Surjective φ := by
      intro y
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective y
      exact ⟨⟨k, AddMonoidHom.mem_ker.mpr (zero_mul k)⟩, hk⟩
    have hker : (AddMonoidHom.mulLeft (2 : ℤ)).range.comap K.subtype = φ.ker := by
      ext x
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddMonoidHom.mem_range]
      show (∃ y, 2 * y = (x : ℤ)) ↔ ((x : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, hc.symm⟩
      · rintro ⟨c, hc⟩
        exact ⟨c, hc.symm⟩
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)⟩
  have hB : periodicHomologyIs 0 2 1 := by
    let K := (AddMonoidHom.mulLeft (2 : ℤ)).ker
    have hK : Subsingleton K := by
      constructor
      intro a b
      have ha : (2 : ℤ) * a = 0 := AddMonoidHom.mem_ker.mp a.2
      have hb : (2 : ℤ) * b = 0 := AddMonoidHom.mem_ker.mp b.2
      apply Subtype.ext
      rw [(mul_eq_zero.mp ha).resolve_left two_ne_zero, (mul_eq_zero.mp hb).resolve_left two_ne_zero]
    have hs : Subsingleton (periodicHomology 0 2) :=
      (QuotientAddGroup.mk'_surjective
        ((AddMonoidHom.mulLeft (0 : ℤ)).range.comap K.subtype)).subsingleton
    exact Nonempty.intro
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _ }
  have e0 : Even (0 : ℤ) := by decide
  have e1 : ¬ Even (-1 : ℤ) := by decide
  by_cases h : Even n
  · have hs : conjugationSign n = 1 := if_pos h
    simp only [tateRealPlaceIs, hs, if_pos h, if_pos e0, if_neg e1]
    exact ⟨hA, hB⟩
  · have hs : conjugationSign n = -1 := if_neg h
    simp only [tateRealPlaceIs, hs, if_pos e0, if_neg h, if_neg e1]
    exact ⟨hB, hA⟩
