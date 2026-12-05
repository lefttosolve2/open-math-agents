import OMAStatements.S_mo_194343
import Mathlib

open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  intro p hp hp3 K _ _ _ z hz
  refine ⟨fun l hl => ⟨?_, ?_⟩, ?_⟩
  · -- a prime over `l` containing a nonzero subset sum forces `l` to divide its norm
    rintro ⟨I, hI, P, hP, hPl, hmem⟩
    have h1 : (Algebra.norm ℤ (OMA.S_mo_194343.rootSum z I)).natAbs ∣
        OMA.S_mo_194343.normProduct (p := p) z := by
      unfold OMA.S_mo_194343.normProduct
      apply Finset.dvd_prod_of_mem
        (fun I : Finset (Fin (p - 1)) => (Algebra.norm ℤ (OMA.S_mo_194343.rootSum z I)).natAbs)
      simp [hI]
    refine dvd_trans ?_ h1
    have h2 : ((Ideal.absNorm (Ideal.span {OMA.S_mo_194343.rootSum z I}) : ℕ) : 𝓞 K) ∈ P :=
      ((Ideal.span_singleton_le_iff_mem P).mpr hmem) (Ideal.absNorm_mem _)
    rw [Ideal.absNorm_span_singleton] at h2
    have h3 : (((Algebra.norm ℤ (OMA.S_mo_194343.rootSum z I)).natAbs : ℕ) : ℤ) ∈ P.under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap]
      simpa using h2
    rw [hPl, Ideal.mem_span_singleton] at h3
    exact Int.natCast_dvd_natCast.mp h3
  · -- a prime dividing the product divides one norm, hence the absolute norm of a principal ideal
    intro hdvd
    unfold OMA.S_mo_194343.normProduct at hdvd
    obtain ⟨I, hIf, hI⟩ := (Nat.Prime.prime hl).exists_mem_finset_dvd hdvd
    have hI0 : OMA.S_mo_194343.rootSum z I ≠ 0 := by simpa using hIf
    rw [← Ideal.absNorm_span_singleton] at hI
    obtain ⟨P, hPmax, hPl, hPdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl _ hI
    exact ⟨I, hI0, P, hPmax.isPrime, hPl,
      (Ideal.dvd_iff_le.mp hPdvd) (Ideal.mem_span_singleton_self _)⟩
  · -- every prime over `p` contains `z - 1`, so a subset sum is congruent to its number of terms
    rintro ⟨I, hI, P, hP, hPp, hmem⟩
    have hpP : ((p : ℕ) : 𝓞 K) ∈ P := by
      have h : ((p : ℕ) : ℤ) ∈ P.under ℤ := by
        rw [hPp]
        exact Ideal.mem_span_singleton_self _
      rw [Ideal.under_def, Ideal.mem_comap] at h
      simpa using h
    have hz1 : z - 1 ∈ P := by
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (z - 1) 1
      have hzp : z ^ p = 1 := hz.pow_eq_one
      have hpow : (z - 1) ^ p = -((p : 𝓞 K) * ((z - 1) * r)) := by
        rw [sub_add_cancel, hzp] at hr
        linear_combination -hr
      apply hP.mem_of_pow_mem p
      rw [hpow]
      exact neg_mem (P.mul_mem_right _ hpP)
    have hsum : OMA.S_mo_194343.rootSum z I - (I.card : 𝓞 K) ∈ P := by
      unfold OMA.S_mo_194343.rootSum
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      have hd : z - 1 ∣ z ^ i.val - 1 := by
        simpa using sub_dvd_pow_sub_pow z 1 i.val
      simpa using Ideal.mem_of_dvd P hd hz1
    have hcard : ((I.card : ℕ) : 𝓞 K) ∈ P := by
      have h := sub_mem hmem hsum
      simpa using h
    have hcardZ : ((I.card : ℕ) : ℤ) ∈ P.under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap]
      simpa using hcard
    rw [hPp, Ideal.mem_span_singleton] at hcardZ
    have hdvd : p ∣ I.card := Int.natCast_dvd_natCast.mp hcardZ
    have hlt : I.card < p := by
      have h := Finset.card_le_univ I
      rw [Fintype.card_fin] at h
      omega
    have h0 : I.card = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    rw [Finset.card_eq_zero] at h0
    subst h0
    exact hI (by simp [OMA.S_mo_194343.rootSum])
