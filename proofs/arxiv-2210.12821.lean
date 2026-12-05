import OMAStatements.S_arxiv_2210_12821
import Mathlib

open OMA.S_arxiv_2210_12821

namespace OMA.P_arxiv_2210_12821


theorem three_ne {K : Type} [Field K] [Fintype K] (h : Fintype.card K % 3 ≠ 0) : (3 : K) ≠ 0 := by
  intro h3
  have h1 : addOrderOf (1 : K) ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h3)
  have h2 : addOrderOf (1 : K) ∣ Fintype.card K := addOrderOf_dvd_card
  rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h4 | h4
  · rw [AddMonoid.addOrderOf_eq_one_iff] at h4
    exact one_ne_zero h4
  · rw [h4] at h2
    omega

theorem roots_of_disc {K : Type} [Field K] {β : K} (hβ : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' : (t - 2 * β) ^ 2 * (t + β) = 0 := by linear_combination h + hβ
    rcases mul_eq_zero.1 h' with h1 | h1
    · right
      linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 h1
    · left
      linear_combination h1
  · rintro (rfl | rfl)
    · linear_combination -hβ
    · linear_combination -hβ

theorem two_roots_iff {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2 ↔ 1 + 4 * β ^ 3 = 0 := by
  constructor
  · intro h
    obtain ⟨r, s, hrs, hset⟩ := Set.ncard_eq_two.1 h
    have hr : r ^ 3 - 3 * β * r ^ 2 - 1 = 0 := by
      have : r ∈ {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} := by rw [hset]; simp
      exact this
    have hs : s ^ 3 - 3 * β * s ^ 2 - 1 = 0 := by
      have : s ∈ {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} := by rw [hset]; simp
      exact this
    have key : r ^ 2 + r * s + s ^ 2 - 3 * β * (r + s) = 0 := by
      have h0 : (r - s) * (r ^ 2 + r * s + s ^ 2 - 3 * β * (r + s)) = 0 := by
        linear_combination hr - hs
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hrs)
    have hu : (3 * β - r - s) ^ 3 - 3 * β * (3 * β - r - s) ^ 2 - 1 = 0 := by
      linear_combination hr + (3 * β - r - s - r) * key
    have hu' : (3 * β - r - s) ∈ ({r, s} : Set K) := by rw [← hset]; exact hu
    have fin : ∀ r s : K, r ^ 3 - 3 * β * r ^ 2 - 1 = 0 →
        r ^ 2 + r * s + s ^ 2 - 3 * β * (r + s) = 0 → 3 * β - r - s = r → 1 + 4 * β ^ 3 = 0 := by
      intro r s hr key hu
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hr
      have h1 : r * (r + 2 * s) = 0 := by linear_combination -key - (r + s) * hu
      have h2 : r + 2 * s = 0 := (mul_eq_zero.1 h1).resolve_left hr0
      have h4 : 3 * (r - 2 * β) = 0 := by linear_combination -2 * hu - h2
      have h5 : r = 2 * β := by
        have := (mul_eq_zero.1 h4).resolve_left h3
        linear_combination this
      rw [h5] at hr
      linear_combination -hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
    rcases hu' with h1 | h1
    · exact fin r s hr key h1
    · exact fin s r hs (by linear_combination key) (by linear_combination h1)
  · intro h
    rw [roots_of_disc h]
    refine Set.ncard_pair ?_
    intro hβ
    have h0 : 3 * β = 0 := by linear_combination -hβ
    have hβ0 : β = 0 := (mul_eq_zero.1 h0).resolve_left h3
    rw [hβ0] at h
    simp at h

end OMA.P_arxiv_2210_12821

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ h2 hq
    have h3 : (3 : K) ≠ 0 := OMA.P_arxiv_2210_12821.three_ne (by omega)
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} =
        {β : K | 1 + 4 * β ^ 3 = 0} := by
      ext β
      exact OMA.P_arxiv_2210_12821.two_roots_iff h3 β
    rw [hset]
    have hcop : (Nat.card Kˣ).Coprime 3 := by
      rw [Nat.card_units, Nat.card_eq_fintype_card]
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 ?_)
      omega
    have hc : (-1 / 4 : K) ≠ 0 := by
      simp [h4]
    obtain ⟨b, hb⟩ := (powCoprime hcop).surjective (Units.mk0 (-1 / 4 : K) hc)
    rw [powCoprime_apply] at hb
    have hb' : (b : K) ^ 3 = -1 / 4 := by
      have := congrArg (fun u : Kˣ => (u : K)) hb
      simpa using this
    rw [Set.ncard_eq_one]
    refine ⟨(b : K), ?_⟩
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have hβ3 : β ^ 3 = -1 / 4 := by
        field_simp
        linear_combination h
      have hβ0 : β ≠ 0 := by
        rintro rfl
        simp at h
      have : Units.mk0 β hβ0 = b := by
        apply (powCoprime hcop).injective
        rw [powCoprime_apply, powCoprime_apply, hb]
        ext
        simpa using hβ3
      rw [← this]; rfl
    · rintro rfl
      rw [hb']
      field_simp
      norm_num
  · intro K _ _ h2 hq hcube
    have h3 : (3 : K) ≠ 0 := OMA.P_arxiv_2210_12821.three_ne (by omega)
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
      ext β
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [OMA.P_arxiv_2210_12821.two_roots_iff h3 β]
      intro h
      exact hcube ⟨-2 * β, by linear_combination (-2 : K) * h⟩
    rw [hset, Set.ncard_empty]
  · intro K _ h3 β hβ
    refine ⟨OMA.P_arxiv_2210_12821.roots_of_disc hβ, ?_⟩
    intro h
    have h0 : 3 * β = 0 := by linear_combination -h
    have hβ0 : β = 0 := (mul_eq_zero.1 h0).resolve_left h3
    rw [hβ0] at hβ
    simp at hβ
