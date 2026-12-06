import OMAStatements.S_mo_300929
import Mathlib

/-!
# Proof of mo-300929: Spreading out Spec(Z[1/2]) over Spec(Z)

We show `A = Localization.Away (2 : ℤ)` is of finite type over `ℤ`, prove `m₂` and `m₃` are
distinct maximal ideals of `ℤ`, classify ring homomorphisms `A →+* K` into any field `K` via
`IsLocalization.Away.lift` and `IsLocalization.ringHom_ext`, and deduce nonemptiness over `ℂ`
and `ℤ ⧸ m₃` versus emptiness over `ℤ ⧸ m₂`.
-/

namespace OMA.P_mo_300929

theorem main_proof : type_of% @OMA.S_mo_300929.main := by
  dsimp only
  let A := Localization.Away (2 : ℤ)
  let m₂ := RingHom.ker (Int.castRingHom (ZMod 2))
  let m₃ := RingHom.ker (Int.castRingHom (ZMod 3))
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm₂ : m₂.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)
  have hm₃ : m₃.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)
  have h2m2 : (2 : ℤ) ∈ m₂ := by
    rw [RingHom.mem_ker]
    decide
  have h2m3 : (2 : ℤ) ∉ m₃ := by
    rw [RingHom.mem_ker]
    decide
  have hne : m₂ ≠ m₃ := fun h => h2m3 (h ▸ h2m2)
  have hfield : ∀ (K : Type) [Field K],
      Subsingleton (A →+* K) ∧ (Nonempty (A →+* K) ↔ (2 : K) ≠ 0) := by
    intro K _
    refine ⟨⟨fun f g => ?_⟩, ?_⟩
    · refine IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ)) ?_
      exact RingHom.ext_int _ _
    · constructor
      · rintro ⟨f⟩
        have hu : IsUnit (algebraMap ℤ A 2) := IsLocalization.Away.algebraMap_isUnit 2
        have huf : IsUnit (f (algebraMap ℤ A 2)) := hu.map f
        have heq : f (algebraMap ℤ A 2) = (2 : K) := by
          simp only [map_ofNat]
        rw [heq] at huf
        exact huf.ne_zero
      · intro h2
        have hu : IsUnit (Int.castRingHom K 2) := by
          simpa [isUnit_iff_ne_zero] using h2
        exact ⟨IsLocalization.Away.lift 2 hu⟩
  refine ⟨inferInstance, hm₂, hm₃, hne, hfield, (hfield ℂ).2.mpr (by norm_num), ?_, ?_⟩
  · refine ⟨fun f => ?_⟩
    have hu : IsUnit (algebraMap ℤ A 2) := IsLocalization.Away.algebraMap_isUnit 2
    have huf : IsUnit (f (algebraMap ℤ A 2)) := hu.map f
    have h2zero : (algebraMap ℤ (ℤ ⧸ m₂) 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr h2m2
    have heq : f (algebraMap ℤ A 2) = 0 := by
      rw [map_ofNat, map_ofNat]
      have hmk : (2 : ℤ ⧸ m₂) = algebraMap ℤ (ℤ ⧸ m₂) 2 := by simp only [map_ofNat]
      rw [hmk, h2zero]
    rw [heq] at huf
    have h01 : (0 : ℤ ⧸ m₂) = 1 := by
      rcases huf with ⟨u, hu0⟩
      calc (0 : ℤ ⧸ m₂) = 0 * (u⁻¹ : (ℤ ⧸ m₂)ˣ) := by simp
        _ = (u : ℤ ⧸ m₂) * (u⁻¹ : (ℤ ⧸ m₂)ˣ) := by rw [hu0]
        _ = 1 := u.mul_inv
    have h1m2 : (1 : ℤ) ∈ m₂ := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h01.symm)
    rw [RingHom.mem_ker] at h1m2
    revert h1m2
    decide
  · have h3m3 : (3 : ℤ) ∈ m₃ := by
      rw [RingHom.mem_ker]
      decide
    have h3z : (algebraMap ℤ (ℤ ⧸ m₃) 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h3m3
    have h21 : (algebraMap ℤ (ℤ ⧸ m₃) 2) * (algebraMap ℤ (ℤ ⧸ m₃) (-1)) = 1 := by
      rw [← map_mul, show (2 : ℤ) * (-1) = 1 - 3 by norm_num, map_sub, map_one, h3z, sub_zero]
    have h12 : (algebraMap ℤ (ℤ ⧸ m₃) (-1)) * (algebraMap ℤ (ℤ ⧸ m₃) 2) = 1 := by
      rw [mul_comm, h21]
    have hu2 : IsUnit (algebraMap ℤ (ℤ ⧸ m₃) 2) :=
      ⟨⟨algebraMap ℤ (ℤ ⧸ m₃) 2, algebraMap ℤ (ℤ ⧸ m₃) (-1), h21, h12⟩, rfl⟩
    exact ⟨IsLocalization.Away.lift 2 hu2⟩

end OMA.P_mo_300929

theorem OMA.solution : type_of% @OMA.S_mo_300929.main := OMA.P_mo_300929.main_proof
