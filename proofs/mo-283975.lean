import OMAStatements.S_mo_283975
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283975.main) := by
  intro h
  haveI hFT : @Algebra.FiniteType ℤ (Localization.Away (2 : ℤ)) _ _ (Ring.toIntAlgebra _) := by
    convert IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (2 : ℤ))
      (Localization.Away (2 : ℤ)) <;> first | rfl | exact Subsingleton.elim _ _
  haveI hFl : Module.Flat ℤ (Localization.Away (2 : ℤ)) := by
    convert IsLocalization.flat (Localization.Away (2 : ℤ)) (Submonoid.powers (2 : ℤ)) <;>
      first | rfl | exact Subsingleton.elim _ _
  haveI : IsDomain (Localization.Away (2 : ℤ)) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (2 : ℤ) ≠ 0))
  obtain ⟨d, g, hinj, hfin⟩ := @h (Localization.Away (2 : ℤ)) _ _ hFT hFl
  have hinjA : Function.Injective (fun z : ℤ => (z : Localization.Away (2 : ℤ))) := by
    intro x y hxy
    have hi := IsLocalization.injective (Localization.Away (2 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (2 : ℤ) ≠ 0))
    apply hi
    simp only [eq_intCast]
    exact hxy
  have key : ∀ (a : ℤ) (m : Submonoid.powers (2 : ℤ)),
      ((m : ℤ) : Localization.Away (2 : ℤ)) * IsLocalization.mk' (Localization.Away (2 : ℤ)) a m =
        (a : Localization.Away (2 : ℤ)) := by
    intro a m
    have := IsLocalization.mk'_spec' (Localization.Away (2 : ℤ)) a m
    simp only [eq_intCast] at this
    exact this
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsurj : Function.Surjective (algebraMap ℤ (MvPolynomial (Fin 0) ℤ)) := by
      rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.C_surjective _
    have hcomp := hfin.comp (RingHom.Finite.of_surjective _ hsurj)
    have hfinZ : (Int.castRingHom (Localization.Away (2 : ℤ))).Finite := by
      convert hcomp using 1
      exact RingHom.ext_int _ _
    haveI : Module.Finite ℤ (Localization.Away (2 : ℤ)) := by
      unfold RingHom.Finite at hfinZ
      convert hfinZ <;> first | rfl | exact Subsingleton.elim _ _
    have hle : (⊤ : Submodule ℤ (Localization.Away (2 : ℤ))) ≤
        (Ideal.span {(2 : ℤ)}) • (⊤ : Submodule ℤ (Localization.Away (2 : ℤ))) := by
      intro x _
      have k2 := key 1 ⟨2, Submonoid.mem_powers 2⟩
      have hx : x = (2 : ℤ) • (x * IsLocalization.mk' (Localization.Away (2 : ℤ)) (1 : ℤ)
          (⟨2, Submonoid.mem_powers 2⟩ : Submonoid.powers (2 : ℤ))) := by
        simp only [zsmul_eq_mul, eq_intCast] at k2 ⊢
        push_cast at k2 ⊢
        rw [mul_left_comm, k2, mul_one]
      rw [hx]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) trivial
    obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ ⊤
      Module.Finite.fg_top hle
    have h1 : r • (1 : Localization.Away (2 : ℤ)) = 0 := hr 1 trivial
    simp only [zsmul_eq_mul, Algebra.smul_def, eq_intCast, mul_one] at h1
    have hr0 : r = 0 := hinjA (by simp only [h1, Int.cast_zero])
    rw [hr0, zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton] at hr1
    norm_num at hr1
  · obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.mk'_surjective (Submonoid.powers (2 : ℤ))
      (g (MvPolynomial.X ⟨0, hd⟩))
    have hzero : g (MvPolynomial.C (m : ℤ) * MvPolynomial.X ⟨0, hd⟩ - MvPolynomial.C a) = 0 := by
      rw [map_sub, map_mul]
      simp only [eq_intCast, map_intCast]
      rw [← hm, key, sub_self]
    have hp := hinj (hzero.trans (map_zero g).symm)
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single ⟨0, hd⟩ 1)) hp
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      MvPolynomial.coeff_zero] at hc
    obtain ⟨k, hk⟩ := m.2
    have : (m : ℤ) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ (by norm_num)
    apply this
    simpa using hc
