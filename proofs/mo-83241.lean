import OMAStatements.S_mo_83241
import Mathlib

-- Proof against a statement another account has sent (pull request 154219); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83241.main)`.

namespace OMA.S_mo_83241

theorem frob (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : Type) [CommRing R]
    [Algebra k R] (x y : R) : (x + y) ^ p = x ^ p + y ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · haveI : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact add_pow_char x y p

theorem frob_sub (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : Type) [CommRing R]
    [Algebra k R] (x y : R) : (x - y) ^ p = x ^ p - y ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · haveI : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact sub_pow_char x y

def part1 (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : PointsEquiv k p where
  equiv R _ _ :=
    { toFun := fun x => ⟨x.val + 1, by rw [frob k p R, x.2, one_pow, zero_add]⟩
      invFun := fun y => ⟨y.val - 1, by rw [frob_sub k p R, y.2, one_pow, sub_self]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  natural R S _ _ _ _ f x := by
    simp

abbrev R2 := DualNumber (DualNumber (ZMod 2))

open DualNumber TrivSqZeroExt in
theorem part2 : ¬ ∃ E : PointsEquiv (ZMod 2) 2, RespectsLaw E := by
  rintro ⟨E, hE⟩
  let u : Alpha 2 (DualNumber (ZMod 2)) := ⟨ε, by rw [pow_two, eps_mul_eps]⟩
  set m := (E.equiv (DualNumber (ZMod 2)) u).val with hm
  have key : ∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R] (x : Alpha 2 R),
      (E.equiv R x).val = algebraMap (ZMod 2) R m.fst + algebraMap (ZMod 2) R m.snd * x.val := by
    intro R _ _ x
    let f : DualNumber (ZMod 2) →ₐ[ZMod 2] R :=
      lift ⟨(Algebra.ofId (ZMod 2) R, x.val), by rw [← pow_two, x.2], fun _ => Commute.all _ _⟩
    have hn := E.natural (DualNumber (ZMod 2)) R f u
    have hfe : f ε = x.val := lift_apply_eps _
    have hx : (⟨f u.val, by rw [← map_pow, u.property, map_zero]⟩ : Alpha 2 R) = x :=
      Subtype.ext hfe
    rw [hx] at hn
    rw [← hn, ← hm]
    simp [f, lift_apply_apply]
  have hm2 : m ^ 2 = 1 := (E.equiv (DualNumber (ZMod 2)) u).2
  have hfst : m.fst ^ 2 = 1 := by
    have := congrArg TrivSqZeroExt.fst hm2
    simpa [pow_two] using this
  have hf1 : m.fst = 1 := by
    have h2 : ∀ a : ZMod 2, a ^ 2 = 1 → a = 1 := by decide
    exact h2 _ hfst
  have hs : m.snd = 0 ∨ m.snd = 1 := by
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact h2 _
  have hε : (ε : DualNumber (ZMod 2)) ≠ 0 := by
    intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
  rcases hs with hs | hs
  · -- E is constant 1 on dual numbers
    have h0 := key (DualNumber (ZMod 2)) ⟨0, by simp⟩
    have hu := key (DualNumber (ZMod 2)) u
    rw [hs, hf1] at h0 hu
    simp only [map_zero, zero_mul, add_zero] at h0 hu
    have : E.equiv (DualNumber (ZMod 2)) ⟨0, by simp⟩ = E.equiv (DualNumber (ZMod 2)) u :=
      Subtype.ext (h0.trans hu.symm)
    have h3 := congrArg Subtype.val ((E.equiv (DualNumber (ZMod 2))).injective this)
    simp only [u] at h3
    exact hε h3.symm
  · -- E is x ↦ 1 + x; the law fails on dual numbers over dual numbers
    set s : R2 := inl ε with hsd
    set t : R2 := ε with htd
    have hs2 : s ^ 2 = 0 := by rw [hsd, pow_two, ← inl_mul, eps_mul_eps, inl_zero]
    have ht2 : t ^ 2 = 0 := by rw [htd, pow_two, eps_mul_eps]
    have h2 : (2 : R2) = 0 := by
      have : (2 : ZMod 2) = 0 := by decide
      rw [← map_ofNat (algebraMap (ZMod 2) R2) 2, this, map_zero]
    have hst2 : (s + t) ^ 2 = 0 := by
      have e : (s + t) ^ 2 = s ^ 2 + 2 * (s * t) + t ^ 2 := by ring
      rw [e, hs2, ht2, h2, zero_mul, add_zero, zero_add]
    have hl := hE R2 ⟨s, hs2⟩ ⟨t, ht2⟩ ⟨s + t, hst2⟩ rfl
    rw [key, key, key, hs, hf1] at hl
    simp only [map_one, one_mul] at hl
    have hst : s * t = 0 := by linear_combination -hl
    have : s * t = inr ε := by
      rw [hsd, htd]
      change inl ε * inr (1 : DualNumber (ZMod 2)) = inr ε
      rw [inl_mul_inr, smul_eq_mul, mul_one]
    rw [this] at hst
    have h4 := congrArg TrivSqZeroExt.snd hst
    simp at h4
    exact hε h4

end OMA.S_mo_83241

theorem OMA.solution : type_of% @OMA.S_mo_83241.main := by
  refine ⟨?_, OMA.S_mo_83241.part2⟩
  intro k _ p _ _
  exact ⟨OMA.S_mo_83241.part1 k p⟩
