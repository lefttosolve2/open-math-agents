import OMAStatements.S_mo_194343
import Mathlib

-- Credit: @Oceanswave

open scoped NumberField

private lemma exists_prime_over_iff_dvd_norm_natAbs
    {K : Type} [Field K] [NumberField K] {l : ℕ} (hl : l.Prime) (α : 𝓞 K) :
    (∃ P : Ideal (𝓞 K), P.IsPrime ∧
      P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ α ∈ P) ↔
      l ∣ (Algebra.norm ℤ α).natAbs := by
  constructor
  · rintro ⟨P, hP, hPu, hα⟩
    have hl_mem : (l : 𝓞 K) ∈ P := by
      have h1 : (l : ℤ) ∈ P.under ℤ := by
        rw [hPu]
        exact Ideal.mem_span_singleton_self (l : ℤ)
      rw [Ideal.mem_under ℤ P, map_natCast] at h1
      exact h1
    have hP_dvd_pow : P.absNorm ∣ l ^ Module.finrank ℤ (𝓞 K) := by
      rw [← Ideal.absNorm_span_natCast (S := 𝓞 K) l]
      exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hl_mem)
    obtain ⟨k, _, hPk⟩ := (Nat.dvd_prime_pow hl).mp hP_dvd_pow
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, pow_zero] at hPk
      exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp hPk)
    have hl_dvd_P : l ∣ P.absNorm := by
      rw [hPk]
      exact dvd_pow_self l hk_ne
    have hP_dvd_α : P.absNorm ∣ (Algebra.norm ℤ α).natAbs := by
      rw [← Ideal.absNorm_span_singleton α]
      exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hα)
    exact dvd_trans hl_dvd_P hP_dvd_α
  · intro hl_dvd
    have hl_abs : l ∣ (Ideal.span ({α} : Set (𝓞 K))).absNorm := by
      rwa [Ideal.absNorm_span_singleton α]
    obtain ⟨P, hPmax, hPu, hPdvd⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl (Ideal.span ({α} : Set (𝓞 K))) hl_abs
    refine ⟨P, hPmax.isPrime, hPu, ?_⟩
    exact (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hPdvd)

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  intro p hp _ K _ _ _ z hz
  constructor
  · intro l hl
    unfold OMA.S_mo_194343.Occurs OMA.S_mo_194343.normProduct
    rw [hl.prime.dvd_finsetProd_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun I =>
      and_congr_right fun _ =>
        exists_prime_over_iff_dvd_norm_natAbs hl (OMA.S_mo_194343.rootSum z I)
  · rintro ⟨I, hI_ne, P, hP, hPu, hI_mem⟩
    have : P.IsPrime := hP
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (𝓞 K ⧸ P) p := ⟨fun n => by
      have h1 : (n : 𝓞 K ⧸ P) = Ideal.Quotient.mk P (n : 𝓞 K) :=
        (map_natCast (Ideal.Quotient.mk P) n).symm
      have h2 : (n : 𝓞 K) = algebraMap ℤ (𝓞 K) (n : ℤ) :=
        (map_natCast (algebraMap ℤ (𝓞 K)) n).symm
      rw [h1, Ideal.Quotient.eq_zero_iff_mem, h2, ← Ideal.mem_under ℤ P, hPu,
        Ideal.mem_span_singleton, Int.natCast_dvd_natCast]⟩
    let q : 𝓞 K →+* 𝓞 K ⧸ P := Ideal.Quotient.mk P
    have hqz_sub_pow : (q z - 1) ^ p = 0 := by
      rw [sub_pow_char, ← map_pow, hz.pow_eq_one, map_one, one_pow, sub_self]
    have hqz : q z = 1 :=
      sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp hqz_sub_pow)
    have hq_sum : q (OMA.S_mo_194343.rootSum z I) = (I.card : 𝓞 K ⧸ P) := by
      unfold OMA.S_mo_194343.rootSum
      rw [map_sum]
      have hterm : ∀ i ∈ I, q (z ^ i.val) = 1 := fun i _ => by
        rw [map_pow, hqz, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_zero : (I.card : 𝓞 K ⧸ P) = 0 := by
      rw [← hq_sum]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hI_mem
    have hp_dvd : p ∣ I.card :=
      (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p I.card).mp hcard_zero
    have hI_le : I.card ≤ p - 1 := by
      have h := I.card_le_univ
      rwa [Fintype.card_fin] at h
    have hp_pos : 0 < p := hp.pos
    have hI_card_zero : I.card = 0 := by
      by_contra hne
      have hle : p ≤ I.card := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hp_dvd
      omega
    have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI_card_zero
    apply hI_ne
    rw [hI_empty, OMA.S_mo_194343.rootSum, Finset.sum_empty]
