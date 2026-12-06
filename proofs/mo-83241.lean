import OMAStatements.S_mo_83241
import Mathlib

namespace OMA.X_mo_83241

open OMA.S_mo_83241 TrivSqZeroExt

theorem add_one_pow {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (h0 : (p : R) = 0) (x : R) :
    (x + 1) ^ p = x ^ p + 1 := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp x 1
  rw [hr, h0]; simp

theorem char_zero_alg (k : Type) [Field k] (p : ℕ) [CharP k p] (R : Type) [CommRing R]
    [Algebra k R] : (p : R) = 0 := by
  have h : (p : k) = 0 := CharP.cast_eq_zero k p
  have h2 : algebraMap k R (p : k) = 0 := by rw [h, map_zero]
  rwa [map_natCast] at h2

/-- Translation by one. -/
def trans (k : Type) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] : PointsEquiv k p where
  equiv R _ _ :=
    { toFun := fun x => ⟨x.val + 1, by
        rw [add_one_pow hp.out (char_zero_alg k p R), x.property, zero_add]⟩
      invFun := fun y => ⟨y.val - 1, by
        have h := add_one_pow hp.out (char_zero_alg k p R) (y.val - 1)
        rw [sub_add_cancel, y.property] at h
        linear_combination -h⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  natural R S _ _ _ _ f x := by
    simp

abbrev D := DualNumber (ZMod 2)
abbrev R2 := DualNumber D

/-- The algebra map from the dual numbers sending the generator to a square-zero element. -/
noncomputable def homOf (e : R2) (he : e * e = 0) : D →ₐ[ZMod 2] R2 :=
  DualNumber.lift ⟨(Algebra.ofId (ZMod 2) R2, e), he, fun a => mul_comm e (Algebra.ofId (ZMod 2) R2 a)⟩

theorem homOf_eps (e : R2) (he : e * e = 0) : homOf e he DualNumber.eps = e := by
  simp [homOf]

theorem eps_sq : (DualNumber.eps : D) ^ 2 = 0 := by
  rw [sq]; exact DualNumber.eps_mul_eps

/-- The two square-zero generators of the ring of dual numbers over the dual numbers. -/
noncomputable def a1 : R2 := inl DualNumber.eps
noncomputable def a2 : R2 := DualNumber.eps

theorem a1_sq : a1 * a1 = 0 := by
  unfold a1
  rw [← inl_mul, DualNumber.eps_mul_eps, inl_zero]

theorem a2_sq : a2 * a2 = 0 := DualNumber.eps_mul_eps

theorem a12 : a1 * a2 = inr DualNumber.eps := by
  unfold a1 a2
  apply TrivSqZeroExt.ext <;> simp

theorem a12_two : a1 * a2 + a1 * a2 = 0 := by
  rw [a12, ← inr_add]
  have h : (DualNumber.eps : D) + DualNumber.eps = 0 := by
    apply TrivSqZeroExt.ext
    · simp
    · simp
      decide
  rw [h, inr_zero]

theorem a12_ne : a1 * a2 ≠ 0 := by
  rw [a12]
  intro h
  have h6 := congrArg TrivSqZeroExt.snd (congrArg TrivSqZeroExt.snd h)
  simp at h6

theorem a3_sq : (a1 + a2) * (a1 + a2) = 0 := by
  have : (a1 + a2) * (a1 + a2) = a1 * a1 + a2 * a2 + (a1 * a2 + a1 * a2) := by ring
  rw [this, a1_sq, a2_sq, a12_two]; simp

end OMA.X_mo_83241

open OMA.S_mo_83241 OMA.X_mo_83241 TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_83241.main := by
  refine ⟨fun k _ p _ _ => ⟨trans k p⟩, ?_⟩
  rintro ⟨E, hE⟩
  -- the value at zero is one
  have hzero : (E.equiv D ⟨0, by simp⟩).val = 1 := by
    have h1 := hE D ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩ (by simp)
    have h2 := (E.equiv D ⟨0, by simp⟩).property
    rw [sq] at h2
    rw [h2] at h1
    exact h1
  -- the value at eps is 1 + eps
  have heps : (E.equiv D ⟨DualNumber.eps, eps_sq⟩).val = 1 + DualNumber.eps := by
    have hne : (E.equiv D ⟨DualNumber.eps, eps_sq⟩).val ≠ 1 := by
      intro h
      have h3 : E.equiv D ⟨DualNumber.eps, eps_sq⟩ = E.equiv D ⟨0, by simp⟩ :=
        Subtype.ext (h.trans hzero.symm)
      have h4 := congrArg Subtype.val ((E.equiv D).injective h3)
      have h5 := congrArg TrivSqZeroExt.snd h4
      simp at h5
    have hsq := (E.equiv D ⟨DualNumber.eps, eps_sq⟩).property
    generalize (E.equiv D ⟨DualNumber.eps, eps_sq⟩).val = m at hne hsq
    have key : ∀ a b : ZMod 2, a * a = 1 → ¬ (a = 1 ∧ b = 0) → a = 1 ∧ b = 1 := by decide
    have hf : m.fst * m.fst = 1 := by
      have := congrArg TrivSqZeroExt.fst hsq
      simpa [sq] using this
    have hn : ¬ (m.fst = 1 ∧ m.snd = 0) := by
      rintro ⟨h1, h2⟩
      apply hne
      apply TrivSqZeroExt.ext <;> simp [h1, h2]
    obtain ⟨h1, h2⟩ := key _ _ hf hn
    apply TrivSqZeroExt.ext <;> simp [h1, h2]
  -- transport along algebra maps
  have hval : ∀ (e : R2) (he : e * e = 0) (he' : e ^ 2 = 0),
      (E.equiv R2 ⟨e, he'⟩).val = 1 + e := by
    intro e he he'
    have hn := E.natural D R2 (homOf e he) ⟨DualNumber.eps, eps_sq⟩
    rw [heps] at hn
    have h1 : (homOf e he) (1 + DualNumber.eps) = 1 + e := by
      rw [map_add, map_one, homOf_eps]
    rw [h1] at hn
    rw [hn]
    congr 2
    exact Subtype.ext (homOf_eps e he).symm
  have s1 : a1 ^ 2 = 0 := by rw [sq]; exact a1_sq
  have s2 : a2 ^ 2 = 0 := by rw [sq]; exact a2_sq
  have s3 : (a1 + a2) ^ 2 = 0 := by rw [sq]; exact a3_sq
  have hlaw := hE R2 ⟨a1, s1⟩ ⟨a2, s2⟩ ⟨a1 + a2, s3⟩ rfl
  rw [hval _ a1_sq s1, hval _ a2_sq s2, hval _ a3_sq s3] at hlaw
  exact a12_ne (by linear_combination -hlaw)
