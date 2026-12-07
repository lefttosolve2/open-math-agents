import OMAStatements.S_mo_300929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300929.main := by
  intro A m₂ m₃
  have hlift : ∀ (P : Type) [CommRing P], IsUnit (2 : P) → Nonempty (A →+* P) := by
    intro P _ h
    exact ⟨IsLocalization.Away.lift (2:ℤ) (g := Int.castRingHom P) (by simpa using h)⟩
  have hunit : ∀ (P : Type) [CommRing P] (f : A →+* P), IsUnit (2 : P) := by
    intro P _ f
    have hu := (IsLocalization.Away.algebraMap_isUnit (2:ℤ) : IsUnit (algebraMap ℤ A 2)).map f
    have e : f (algebraMap ℤ A 2) = 2 := by rw [map_ofNat, map_ofNat]
    rw [e] at hu; exact hu
  have h2 : (2:ℤ) ∈ m₂ := by
    simp only [m₂, RingHom.mem_ker, Int.cast_ofNat, eq_intCast]; decide
  have hmax : ∀ (p : ℕ) [Fact p.Prime], (RingHom.ker (Int.castRingHom (ZMod p))).IsMaximal :=
    fun p _ => RingHom.ker_isMaximal_of_surjective _ (ZMod.intCast_surjective)
  refine ⟨(by haveI := IsLocalization.Away.finitePresentation (S := A) (2:ℤ); infer_instance), hmax 2, hmax 3, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h3 : (2:ℤ) ∈ m₃ := h ▸ h2
    simp only [m₃, RingHom.mem_ker, eq_intCast] at h3
    revert h3; decide
  · intro K _
    refine ⟨⟨fun f g => IsLocalization.ringHom_ext (Submonoid.powers (2:ℤ)) (RingHom.ext_int _ _)⟩, ?_⟩
    constructor
    · rintro ⟨f⟩; exact (hunit K f).ne_zero
    · intro h; exact hlift K (IsUnit.mk0 _ h)
  · exact hlift ℂ (IsUnit.mk0 _ two_ne_zero)
  · haveI : m₂.IsMaximal := hmax 2
    refine ⟨fun f => ?_⟩
    have hu := hunit _ f
    have : (2 : ℤ ⧸ m₂) = 0 := by
      rw [show (2 : ℤ ⧸ m₂) = Ideal.Quotient.mk m₂ 2 by simp]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h2
    rw [this] at hu
    exact not_isUnit_zero hu
  · apply hlift
    refine IsUnit.of_mul_eq_one (2 : ℤ ⧸ m₃) ?_
    rw [show (2 : ℤ ⧸ m₃) = Ideal.Quotient.mk m₃ 2 by simp, ← map_mul,
      show (1 : ℤ ⧸ m₃) = Ideal.Quotient.mk m₃ 1 by simp, Ideal.Quotient.eq]
    simp only [m₃, RingHom.mem_ker, eq_intCast]
    decide
