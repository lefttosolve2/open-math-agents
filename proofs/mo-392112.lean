import OMAStatements.S_mo_392112

/-!
# MathOverflow 392112: ascent for projective modules fails

Written with Claude Code (AI-assisted).

Source of the problem: MathOverflow question 392112
(https://mathoverflow.net/questions/392112).

Source of the counterexample: the comment by Z. M on that page (accepted by the asker):
`A = ℤ`, `B = ℤ[T]`, `C = B × ℤ[1/p]` with `T ↦ (T, 1/p)`. We take `p = 2`. This file only
formalizes that counterexample; the mathematical content is due to Z. M.

Proof sketch.
* `ℤ → ℤ[X]` and `ℤ[X] → C` (first coordinate is the identity) are injective.
* `ℤ[X]` is free over `ℤ`, hence projective.
* `C` is generated over `ℤ[X]` by `(1, 0)` and `(0, 1)` because evaluation at `1/2` maps
  `ℤ[X]` onto `ℤ[1/2]`; `ℤ[X]` is Noetherian, so `C` is finitely presented.
* `C` is torsion-free over the Dedekind domain `ℤ`, hence flat.
* `C` is not projective over `ℤ`: a projective module embeds in a free module `C →₀ ℤ`; the
  image of `(0, 1) = 2 ^ n • (0, 1 / 2 ^ n)` has all coordinates divisible by every `2 ^ n`,
  so it is zero, forcing `1 = 0` in `ℤ[1/2]`.
-/

-- Problem mo-392112
-- Credit: @timlantin

open Polynomial

namespace OMA.P392112

/-- The ring `ℤ[1/2]`. -/
abbrev L : Type := Localization.Away (2 : ℤ)

/-- The element `1/2`. -/
noncomputable def x : L := IsLocalization.Away.invSelf (2 : ℤ)

theorem two_mul_x : algebraMap ℤ L 2 * x = 1 := IsLocalization.Away.mul_invSelf 2

/-- The structure map `X ↦ (X, 1/2)`. -/
noncomputable def φ : ℤ[X] →+* ℤ[X] × L :=
  (RingHom.id ℤ[X]).prod (aeval x : ℤ[X] →ₐ[ℤ] L).toRingHom

theorem two_mul_x' : (2 : L) * x = 1 := by simpa using two_mul_x

theorem aeval_surjective : Function.Surjective (aeval x : ℤ[X] →ₐ[ℤ] L) := by
  intro y
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (2 : ℤ)) y
  obtain ⟨s, n, rfl⟩ := s
  refine ⟨C a * X ^ n, ?_⟩
  have h := IsLocalization.mk'_spec L a (⟨2 ^ n, n, rfl⟩ : Submonoid.powers (2 : ℤ))
  simp only [map_mul, map_pow, aeval_C, aeval_X]
  rw [← h, map_pow, mul_assoc, ← mul_pow, two_mul_x, one_pow, mul_one]

theorem int_eq_zero_of_forall_two_pow_dvd (z : ℤ) (h : ∀ n : ℕ, (2 : ℤ) ^ n ∣ z) : z = 0 := by
  by_contra hz
  have h1 := Int.natAbs_dvd_natAbs.mpr (h z.natAbs)
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h1
  have h3 : ((2 : ℤ) ^ z.natAbs).natAbs = 2 ^ z.natAbs := by simp [Int.natAbs_pow]
  have h4 := z.natAbs.lt_two_pow_self
  omega

theorem one_ne_zero_L : (1 : L) ≠ 0 := by
  intro h
  have hinj := IsLocalization.injective L (M := Submonoid.powers (2 : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
  have : (1 : ℤ) = 0 := hinj (by simpa using h)
  exact one_ne_zero this

theorem key : ¬ ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C],
    Function.Injective (algebraMap A B) → Function.Injective (algebraMap B C) →
    Module.Projective A B → Module.FinitePresentation B C → Module.Flat A C →
    Module.Projective A C := by
  intro H
  let _ : Algebra ℤ[X] (ℤ[X] × L) := φ.toAlgebra
  have hfree : Module.Free ℤ ℤ[X] := Module.Free.of_basis (Polynomial.basisMonomials ℤ)
  have hfin : Module.Finite ℤ[X] (ℤ[X] × L) := by
    refine Module.Finite.of_surjective
      ((LinearMap.toSpanSingleton ℤ[X] (ℤ[X] × L) (1, 0)).coprod
        (LinearMap.toSpanSingleton ℤ[X] (ℤ[X] × L) (0, 1))) ?_
    rintro ⟨p, y⟩
    obtain ⟨q, hq⟩ := aeval_surjective y
    refine ⟨(p, q), ?_⟩
    simp [LinearMap.coprod_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, φ, hq]
  have hproj0 :=
    @H ℤ ℤ[X] (ℤ[X] × L) _ _ _ _ _ _ (IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _))
      (RingHom.injective_int _)
      (fun p q h => by
        have := congrArg Prod.fst h
        simpa [RingHom.algebraMap_toAlgebra, φ] using this)
      (Module.Projective.of_free) (Module.finitePresentation_of_finite _ _) inferInstance
  have hproj : Module.Projective ℤ (ℤ[X] × L) := by
    convert hproj0
    all_goals first | rfl | exact Subsingleton.elim _ _
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hproj
  have hzero : s (0, 1) = 0 := by
    ext c
    refine int_eq_zero_of_forall_two_pow_dvd _ fun n => ?_
    have he : ((0, 1) : ℤ[X] × L) = (2 : ℤ) ^ n • ((0, x ^ n) : ℤ[X] × L) := by
      ext
      · simp
      · simp only [Prod.smul_snd]
        rw [zsmul_eq_mul]
        push_cast
        rw [← mul_pow, two_mul_x', one_pow]
    rw [he, map_smul]
    exact ⟨s (0, x ^ n) c, by simp⟩
  have h1 := LinearMap.congr_fun hs (0, 1)
  simp only [LinearMap.comp_apply, hzero, map_zero, LinearMap.id_apply] at h1
  exact one_ne_zero_L (congrArg Prod.snd h1).symm

end OMA.P392112

theorem OMA.solution : type_of% @OMA.S_mo_392112.main := OMA.P392112.key
