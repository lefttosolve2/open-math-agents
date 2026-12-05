import OMAStatements.S_mo_88242
import Mathlib

namespace OMA.X_mo_88242

open Polynomial IntermediateField

theorem abel (p : ℕ) (hp : p ≠ 0) : IsAbelianGalois ℚ (OMA.S_mo_88242.K p) := by
  have hset : {z : ℂ | ∃ k : ℕ, z ^ (p ^ k) = 1} =
      {b : ℂ | ∃ n ∈ Set.range (fun k : ℕ => p ^ k), n ≠ 0 ∧ b ^ n = 1} := by
    ext z
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨p ^ k, ⟨k, rfl⟩, pow_ne_zero _ hp, hk⟩
    · rintro ⟨n, ⟨k, rfl⟩, -, hk⟩
      exact ⟨k, hk⟩
  have h : ∀ n ∈ Set.range (fun k : ℕ => p ^ k), n ≠ 0 → ∃ r : ℂ, IsPrimitiveRoot r n :=
    fun n _ hn => ⟨_, Complex.isPrimitiveRoot_exp n hn⟩
  have := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
    (Set.range (fun k : ℕ => p ^ k)) ℚ ℂ h
  have key := @IsCyclotomicExtension.isAbelianGalois _ ℚ _ _ _ _ this
  unfold OMA.S_mo_88242.K
  rw [hset]
  exact key

theorem not_pow (p : ℕ) (hp : p.Prime) : ∀ b : ℚ, b ^ p ≠ (p : ℚ) := by
  intro b hb
  have := Fact.mk hp
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hb
    exact hp.ne_zero (by exact_mod_cast hb.symm)
  have h1 := padicValRat.pow (p := p) b (k := p)
  rw [hb, padicValRat.self hp.one_lt] at h1
  have hd : (p : ℤ) ∣ 1 := ⟨_, h1⟩
  have := Int.eq_one_of_dvd_one (by positivity) hd
  exact hp.one_lt.ne' (by exact_mod_cast this)

theorem odd_part (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    ¬ ∃ x ∈ OMA.S_mo_88242.K p, x ^ p = (p : ℂ) := by
  rintro ⟨x, hxK, hx⟩
  have := abel p hp.ne_zero
  have hirr : Irreducible (X ^ p - C (p : ℚ)) := X_pow_sub_C_irreducible_of_prime hp (not_pow p hp)
  have hmon : (X ^ p - C (p : ℚ)).Monic := monic_X_pow_sub_C _ hp.ne_zero
  have hroot : aeval x (X ^ p - C (p : ℚ)) = 0 := by simp [hx]
  have hmin : minpoly ℚ x = X ^ p - C (p : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hint : IsIntegral ℚ x := ⟨_, hmon, by rw [← aeval_def]; exact hroot⟩
  set E : IntermediateField ℚ ℂ := ℚ⟮x⟯ with hE
  have hle : E ≤ OMA.S_mo_88242.K p := by
    rw [hE, adjoin_simple_le_iff]; exact hxK
  have hA : IsAbelianGalois ℚ (IntermediateField.restrict hle) :=
    IsAbelianGalois.tower_bot ℚ (IntermediateField.restrict hle) (OMA.S_mo_88242.K p)
  have hN0 : Normal ℚ (IntermediateField.restrict hle) := hA.toIsGalois.to_normal
  have hN : Normal ℚ E := Normal.of_algEquiv (h := hN0) (IntermediateField.restrictAlgEquiv hle).symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have hprim : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hx
    exact hp.ne_zero (by exact_mod_cast hx.symm)
  have hmem : ζ * x ∈ (minpoly ℚ x).aroots ℂ := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [hmin]
    simp [mul_pow, hprim.pow_eq_one, hx]
  let f : E →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨ζ * x, hmem⟩
  have hf : f (AdjoinSimple.gen ℚ x) = ζ * x :=
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have hzx : ζ * x ∈ E := by
    rw [← @AlgHom.fieldRange_of_normal _ _ _ _ _ E hN f, ← hf]
    exact ⟨_, rfl⟩
  have hxE : x ∈ E := mem_adjoin_simple_self ℚ x
  have hζE : ζ ∈ E := by
    have : ζ = (ζ * x) * x⁻¹ := by field_simp
    rw [this]; exact mul_mem hzx (inv_mem hxE)
  have hle2 : ℚ⟮ζ⟯ ≤ E := adjoin_simple_le_iff.mpr hζE
  have hd := IntermediateField.finrank_dvd_of_le_right hle2
  rw [adjoin.finrank hint, hmin, natDegree_X_pow_sub_C,
    adjoin.finrank ((hprim.isIntegral hp.pos).tower_top (A := ℚ)), ← cyclotomic_eq_minpoly_rat hprim hp.pos,
    natDegree_cyclotomic, Nat.totient_prime hp] at hd
  have h3 : p - 1 ∣ p - (p - 1) := Nat.dvd_sub hd dvd_rfl
  have h4 : p - (p - 1) = 1 := by have := hp.one_lt; omega
  rw [h4, Nat.dvd_one] at h3
  omega

theorem two_part : ∃ x ∈ OMA.S_mo_88242.K 2, x ^ 2 = (2 : ℂ) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) with hζ
  have hprim : IsPrimitiveRoot ζ 8 := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have h8 : ζ ^ 8 = 1 := hprim.pow_eq_one
  have h4 : ζ ^ 4 = -1 := by
    have := hprim.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 8)
    exact IsPrimitiveRoot.eq_neg_one_of_two_right (by simpa using this)
  refine ⟨ζ + ζ ^ 7, ?_, ?_⟩
  · apply add_mem
    · exact subset_adjoin ℚ _ ⟨3, by simpa using h8⟩
    · refine subset_adjoin ℚ _ ⟨3, ?_⟩
      rw [← pow_mul, show 7 * 2 ^ 3 = 8 * 7 by norm_num, pow_mul, h8, one_pow]
  · linear_combination (2 * (ζ ^ 4 - 1) + ζ ^ 2 * (ζ ^ 8 - ζ ^ 4 + 1)) * h4

end OMA.X_mo_88242

open OMA.X_mo_88242 in
theorem OMA.solution : type_of% @OMA.S_mo_88242.main :=
  ⟨odd_part, two_part⟩
