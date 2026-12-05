import OMAStatements.S_mo_53075
import Mathlib

open NumberField

/-- Reduction of the integers of the rationals modulo three. -/
noncomputable def OMA.aux53075red : 𝓞 ℚ →+* ZMod 3 :=
  (Int.castRingHom (ZMod 3)).comp (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)

/-- The quadratic character of the field with three elements. -/
noncomputable def OMA.aux53075chi : ZMod 3 → 𝓞 ℚ := fun x => if x = 1 then 1 else -1

theorem OMA.aux53075cyc : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  have h0 : @IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) _ _ (CyclotomicField.algebra 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have e : CyclotomicField.algebra 3 ℚ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [e] at h0
  exact h0

theorem OMA.aux53075cyc2 : @IsCyclotomicExtension {2} ℚ ℚ _ _ DivisionRing.toRatAlgebra := by
  have h0 : @IsCyclotomicExtension {2} ℚ ℚ _ _ (Algebra.id ℚ) := by
    refine ⟨?_, ?_⟩
    · intro n hn hn0
      rw [Set.mem_singleton_iff] at hn
      subst hn
      exact ⟨-1, IsPrimitiveRoot.neg_one 0 (by norm_num)⟩
    · intro x
      exact (Algebra.adjoin ℚ _).algebraMap_mem x
  have e : Algebra.id ℚ = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [e] at h0
  exact h0

-- Counterexample: k = 2, p = 3, a = 0. Then s = 0, t = 1 and the Gauss sum is z + z^2 = -1,
-- so the claim reads -2 ∈ Q for a prime Q above 3, which is absurd.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53075.main) := by
  intro h
  have hcyc3 : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := OMA.aux53075cyc
  have hcyc : @IsCyclotomicExtension {2} ℚ ℚ _ _ DivisionRing.toRatAlgebra := OMA.aux53075cyc2
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) 3 :=
    IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hreduce : Function.Surjective OMA.aux53075red :=
    (ZMod.intCast_surjective).comp Rat.ringOfIntegersEquiv.surjective
  have hP : (RingHom.ker OMA.aux53075red).IsPrime := RingHom.ker_isPrime OMA.aux53075red
  have hpP : ((3 : ℕ) : 𝓞 ℚ) ∈ RingHom.ker OMA.aux53075red := by
    rw [RingHom.mem_ker, map_natCast]
    exact ZMod.natCast_self 3
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker OMA.aux53075red) (⊥ : Ideal (𝓞 (CyclotomicField 3 ℚ)))
    (by
      rw [Ideal.comap_bot_of_injective _
        (RingOfIntegers.algebraMap.injective ℚ (CyclotomicField 3 ℚ))]
      exact bot_le)
  have ho : orderOf (((3 : ℕ)) : ZMod 2) = 1 := by
    rw [orderOf_eq_one_iff]; decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hχ : ∀ x : ZMod 3, x ≠ 0 → OMA.aux53075chi x ^ 2 = 1 ∧
      OMA.aux53075red (OMA.aux53075chi x) =
        x ^ ((3 ^ orderOf (((3 : ℕ)) : ZMod 2) - 1) / 2) := by
    intro x hx
    rw [ho]
    have hx' : x = 1 ∨ x = 2 := by
      revert x; decide
    rcases hx' with rfl | rfl
    · simp [OMA.aux53075chi]
    · refine ⟨by simp [OMA.aux53075chi, h21], ?_⟩
      simp only [OMA.aux53075chi, if_neg h21, map_neg, map_one]
      decide
  have key := h 2 3 (by norm_num) (by norm_num) (by norm_num) ℚ (CyclotomicField 3 ℚ)
    (IsCyclotomicExtension.zeta 3 ℚ (CyclotomicField 3 ℚ)) hζ
    (RingHom.ker OMA.aux53075red) hP hpP Q hQ hQP
    (ZMod 3) OMA.aux53075red hreduce rfl OMA.aux53075chi hχ 0
  have hd : ∀ i, OMA.S_mo_53075.digit 2 3 0 i = 0 := by
    intro i; simp [OMA.S_mo_53075.digit]
  have hz : IsPrimitiveRoot hζ.toInteger 3 := hζ.toInteger_isPrimitiveRoot
  have hz2 : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 := by
    have h1 : hζ.toInteger ≠ 1 := hz.ne_one (by norm_num)
    have h3 : hζ.toInteger ^ 3 = 1 := hz.pow_eq_one
    have h4 : (hζ.toInteger - 1) * (hζ.toInteger ^ 2 + hζ.toInteger + 1) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd (sub_eq_zero.mp h5) h1
    · exact h5
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h1v : (1 : ZMod 3).val = 1 := by decide
  have h2v : (2 : ZMod 3).val = 2 := by decide
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have key2 : hζ.toInteger + hζ.toInteger ^ 2 - 1 ∈ Q := by
    simpa [hd, huniv, Finset.sum_insert, h01, h02, h12, h10, h20, h21, h1v, h2v,
      Algebra.trace_self_apply] using key
  have h3Q : ((3 : ℕ) : 𝓞 (CyclotomicField 3 ℚ)) ∈ Q := by
    have h3 := hpP
    rw [← hQP, Ideal.mem_comap, map_natCast] at h3
    exact h3
  have h1Q : (1 : 𝓞 (CyclotomicField 3 ℚ)) ∈ Q := by
    have e : (1 : 𝓞 (CyclotomicField 3 ℚ)) =
        ((3 : ℕ) : 𝓞 (CyclotomicField 3 ℚ)) + (hζ.toInteger + hζ.toInteger ^ 2 - 1) -
          (hζ.toInteger ^ 2 + hζ.toInteger + 1) := by
      push_cast; ring
    rw [e, hz2, sub_zero]
    exact Q.add_mem h3Q key2
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1Q)
