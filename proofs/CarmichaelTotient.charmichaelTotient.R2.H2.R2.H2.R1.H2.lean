import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2_H2_R1

open scoped BigOperators

namespace CarGame

open Nat

def familyCap (T U : Finset ℕ) (k : ℕ) : ℕ :=
  2 ^ ((1 + ∑ p ∈ U, (p - 1).factorization 2) / k) * ∏ r ∈ T, r

def familyEligible (T A U : Finset ℕ) (k P : ℕ) : Prop :=
  P.Prime ∧
    (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ insert 2 (T ∪ A)) ∧
    (∀ r ∈ U, (P - 1).factorization r = 1) ∧
    (∀ r ∈ T \ U, (P - 1).factorization r ≤ 1) ∧
    (∀ r ∈ A, ¬ r ∣ P - 1) ∧
    k * (P - 1).factorization 2 ≤ 1 + ∑ p ∈ U, (p - 1).factorization 2

private theorem familyProd_ne_zero {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).ne_zero

private theorem familyProd_factorization {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (r : ℕ) : (∏ p ∈ T, p).factorization r = if r ∈ T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    (∑ p ∈ T, p.factorization r) = ∑ p ∈ T, if p = r then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hT p hp).factorization, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' T r (fun _ => 1)

private theorem familyCap_ne_zero {T U : Finset ℕ} {k : ℕ} (hT : ∀ p ∈ T, p.Prime) :
    familyCap T U k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by decide)) (familyProd_ne_zero hT)

private theorem familyCap_factorization {T U : Finset ℕ} {k : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (h2T : 2 ∉ T) (r : ℕ) :
    (familyCap T U k).factorization r =
      if r = 2 then (1 + ∑ p ∈ U, (p - 1).factorization 2) / k
      else if r ∈ T then 1 else 0 := by
  rw [familyCap, Nat.factorization_mul (pow_ne_zero _ (by decide)) (familyProd_ne_zero hT),
    Finsupp.add_apply, familyProd_factorization hT, Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul, Nat.prime_two.factorization, Finsupp.single_apply]
  by_cases hr : r = 2
  · simp [hr, h2T]
  · simp [hr, Ne.symm hr]

theorem familyEligible_iff {T A U : Finset ℕ} {k P : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hA : ∀ p ∈ A, p.Prime) (h2T : 2 ∉ T) (h2A : 2 ∉ A)
    (hTA : Disjoint T A) (hU : U ⊆ T) (hk : 0 < k) :
    familyEligible T A U k P ↔
      P.Prime ∧ P - 1 ∣ familyCap T U k ∧ (∏ r ∈ U, r) ∣ P - 1 := by
  unfold familyEligible
  refine and_congr_right fun hp => ?_
  have hd : P - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hUPrime : ∀ r ∈ U, r.Prime := fun r hr => hT r (hU hr)
  have hProd := familyProd_factorization hUPrime
  have hCap := familyCap_factorization (U := U) (k := k) hT h2T
  rw [← Nat.factorization_prime_le_iff_dvd hd (familyCap_ne_zero hT),
    ← Nat.factorization_prime_le_iff_dvd (familyProd_ne_zero hUPrime) hd]
  constructor
  · rintro ⟨hSupport, hOne, hFree, hExcluded, hTwo⟩
    constructor
    · intro r hr
      rw [hCap]
      by_cases hr2 : r = 2
      · subst r
        rw [if_pos rfl, Nat.le_div_iff_mul_le hk, Nat.mul_comm]
        exact hTwo
      · rw [if_neg hr2]
        by_cases hrT : r ∈ T
        · rw [if_pos hrT]
          by_cases hrU : r ∈ U
          · exact (hOne r hrU).le
          · exact hFree r (Finset.mem_sdiff.mpr ⟨hrT, hrU⟩)
        · rw [if_neg hrT]
          apply (Nat.factorization_eq_zero_of_not_dvd ?_).le
          intro hDiv
          rcases Finset.mem_insert.mp (hSupport r hr hDiv) with heq | hmem
          · exact hr2 heq
          · rcases Finset.mem_union.mp hmem with hmem | hmem
            · exact hrT hmem
            · exact hExcluded r hmem hDiv
    · intro r _
      rw [hProd]
      by_cases hrU : r ∈ U
      · rw [if_pos hrU, hOne r hrU]
      · simp [hrU]
  · rintro ⟨hUpper, hLower⟩
    have hAbsent (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrT : r ∉ T) : ¬ r ∣ P - 1 := by
      have hZero : (P - 1).factorization r = 0 :=
        Nat.eq_zero_of_le_zero (by simpa only [hCap, hr2, hrT, if_false] using hUpper r hr)
      simpa only [Nat.factorization_eq_zero_iff, hr, hd, not_true_eq_false, false_or, or_false]
        using hZero
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hDiv
      by_cases hr2 : r = 2
      · exact Finset.mem_insert.mpr (Or.inl hr2)
      · by_cases hrT : r ∈ T
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hrT)))
        · exact (hAbsent r hr hr2 hrT hDiv).elim
    · intro r hrU
      have hrT := hU hrU
      have hr2 : r ≠ 2 := fun heq => h2T (heq ▸ hrT)
      apply Nat.le_antisymm
      · simpa only [hCap, hr2, hrT, if_false, if_true] using hUpper r (hT r hrT)
      · simpa only [hProd, hrU, if_true] using hLower r (hT r hrT)
    · intro r hr
      have hrT := (Finset.mem_sdiff.mp hr).1
      have hr2 : r ≠ 2 := fun heq => h2T (heq ▸ hrT)
      simpa only [hCap, hr2, hrT, if_false, if_true] using hUpper r (hT r hrT)
    · intro r hr
      exact hAbsent r (hA r hr) (fun heq => h2A (heq ▸ hr))
        (fun hrT => Finset.disjoint_left.mp hTA hrT hr)
    · have h := hUpper 2 Nat.prime_two
      rw [hCap, if_pos rfl, Nat.le_div_iff_mul_le hk, Nat.mul_comm] at h
      exact h

def familyCandidates (T A U : Finset ℕ) (k : ℕ) : Finset ℕ :=
  ((familyCap T U k).divisors.filter (fun d => (d + 1).Prime ∧ (∏ r ∈ U, r) ∣ d)).map
      ⟨Nat.succ, @Nat.succ.inj⟩ \ insert 2 (T ∪ A)

theorem mem_familyCandidates_iff {T A U : Finset ℕ} {k P : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hA : ∀ p ∈ A, p.Prime) (h2T : 2 ∉ T) (h2A : 2 ∉ A)
    (hTA : Disjoint T A) (hU : U ⊆ T) (hk : 0 < k) :
    P ∈ familyCandidates T A U k ↔ familyEligible T A U k P ∧ P ∉ insert 2 (T ∪ A) := by
  rw [familyEligible_iff hT hA h2T h2A hTA hU hk]
  simp only [familyCandidates, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨d, ⟨hDiv, hPrime, hProd⟩, hP⟩, hOut⟩
    change d + 1 = P at hP
    subst P
    exact ⟨⟨hPrime, hDiv.1, hProd⟩, hOut⟩
  · rintro ⟨⟨hPrime, hDiv, hProd⟩, hOut⟩
    have hSucc : P - 1 + 1 = P := Nat.sub_add_cancel hPrime.one_lt.le
    exact ⟨⟨P - 1, ⟨⟨hDiv, familyCap_ne_zero hT⟩, hSucc.symm ▸ hPrime, hProd⟩, hSucc⟩, hOut⟩

theorem familyCandidates_card_le_iff {T A U : Finset ℕ} {k b : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hA : ∀ p ∈ A, p.Prime) (h2T : 2 ∉ T) (h2A : 2 ∉ A)
    (hTA : Disjoint T A) (hU : U ⊆ T) (hk : 0 < k) :
    (familyCandidates T A U k).card ≤ b ↔
      ∀ F : Finset ℕ, (∀ P ∈ F, familyEligible T A U k P) →
        (F \ insert 2 (T ∪ A)).card ≤ b := by
  have hMem {P : ℕ} := mem_familyCandidates_iff (P := P) hT hA h2T h2A hTA hU hk
  constructor
  · intro h F hF
    apply le_trans (Finset.card_le_card ?_) h
    intro P hp
    obtain ⟨hpF, hpOut⟩ := Finset.mem_sdiff.mp hp
    exact hMem.mpr ⟨hF P hpF, hpOut⟩
  · intro h
    apply le_trans (Finset.card_le_card ?_)
      (h (familyCandidates T A U k) fun _ hp => (hMem.mp hp).1)
    intro P hp
    exact Finset.mem_sdiff.mpr ⟨hp, (hMem.mp hp).2⟩

end CarGame

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2_H2_R1.H2 := by
  intro T A U k b ht ha h2t h2a hta hu hk
  exact CarGame.familyCandidates_card_le_iff ht ha h2t h2a hta hu hk
