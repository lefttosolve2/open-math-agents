import OMAStatements.S_arxiv_2210_12821
import Mathlib

lemma OMA.lemB {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K) (hβ : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp at hβ
  constructor
  · ext t
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    have key : t ^ 3 - 3 * β * t ^ 2 - 1 = (t + β) * (t - 2 * β) ^ 2 := by
      linear_combination (-1 : K) * hβ
    rw [key]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · left; linear_combination h
      · right
        have h' := (pow_eq_zero_iff two_ne_zero).mp h
        linear_combination h'
    · rintro (rfl | rfl) <;> ring
  · intro h
    apply hβ0
    have h' : 3 * β = 0 := by linear_combination (-1 : K) * h
    exact (mul_eq_zero.mp h').resolve_left h3

lemma OMA.auxA {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β t₁ t₂ : K)
    (h1 : t₁ ^ 3 - 3 * β * t₁ ^ 2 - 1 = 0)
    (hg : t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 - 3 * β * (t₂ + t₁) = 0)
    (e : 3 * β - t₁ - t₂ = t₁) : 1 + 4 * β ^ 3 = 0 := by
  have h : 3 * (t₁ * (t₁ - 2 * β)) = 0 := by linear_combination hg + (t₂ - t₁) * e
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h3) with h0 | h0
  · subst h0
    simp at h1
  · have ht : t₁ = 2 * β := by linear_combination h0
    subst ht
    linear_combination (-1 : K) * h1

lemma OMA.lemA {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (β : K)
    (h : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2) : 1 + 4 * β ^ 3 = 0 := by
  obtain ⟨t₁, t₂, hne, hS⟩ := Set.ncard_eq_two.mp h
  have h1 : t₁ ^ 3 - 3 * β * t₁ ^ 2 - 1 = 0 := by
    have : t₁ ∈ {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} := by rw [hS]; simp
    exact this
  have h2 : t₂ ^ 3 - 3 * β * t₂ ^ 2 - 1 = 0 := by
    have : t₂ ∈ {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} := by rw [hS]; simp
    exact this
  have hg : t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 - 3 * β * (t₂ + t₁) = 0 := by
    have : (t₂ - t₁) * (t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 - 3 * β * (t₂ + t₁)) = 0 := by
      linear_combination h2 - h1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne.symm)
  have h3' : (3 * β - t₁ - t₂) ^ 3 - 3 * β * (3 * β - t₁ - t₂) ^ 2 - 1 = 0 := by
    linear_combination h1 + (3 * β - t₁ - t₂ - t₁) * hg
  have hmem : (3 * β - t₁ - t₂) ∈ ({t₁, t₂} : Set K) := by rw [← hS]; exact h3'
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with e | e
  · exact OMA.auxA h3 β t₁ t₂ h1 hg e
  · exact OMA.auxA h3 β t₂ t₁ h2 (by linear_combination hg) (by linear_combination e)

lemma OMA.three_ne {K : Type} [Field K] [Fintype K] (h : Fintype.card K % 3 ≠ 0) :
    (3 : K) ≠ 0 := by
  intro h30
  have hd : addOrderOf (1 : K) ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using h30)
  have hc : addOrderOf (1 : K) ∣ Fintype.card K := addOrderOf_dvd_card
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h1
  · rw [AddMonoid.addOrderOf_eq_one_iff] at h1
    exact one_ne_zero h1
  · rw [h1] at hc
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ h2 hcard
    have h3 : (3 : K) ≠ 0 := OMA.three_ne (by omega)
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = 3 * m + 2 := ⟨Fintype.card K / 3, by omega⟩
    have hx : ∀ x : K, x ^ (3 * (2 * m + 1)) = x := by
      intro x
      have e1 : x ^ (Fintype.card K) = x := FiniteField.pow_card x
      have e2 : 3 * (2 * m + 1) = Fintype.card K + (Fintype.card K - 1) := by omega
      have e3 : x * x ^ (Fintype.card K - 1) = x ^ Fintype.card K := by
        rw [← pow_succ']; congr 1; omega
      rw [e2, pow_add, e1, e3, e1]
    have hβ₀ : 1 + 4 * ((-(4 : K)⁻¹) ^ (2 * m + 1)) ^ 3 = 0 := by
      rw [← pow_mul, mul_comm (2 * m + 1) 3, hx, mul_neg, mul_inv_cancel₀ h4, add_neg_cancel]
    have huniq : ∀ β : K, 1 + 4 * β ^ 3 = 0 → β = (-(4 : K)⁻¹) ^ (2 * m + 1) := by
      intro β hβ
      have h' : β ^ 3 * 4 = -1 := by linear_combination hβ
      have h'' : β ^ 3 = -(4 : K)⁻¹ := by rw [(eq_div_iff h4).mpr h']; ring
      rw [← h'', ← pow_mul, hx]
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} =
        {(-(4 : K)⁻¹) ^ (2 * m + 1)} := by
      ext β
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h; exact huniq β (OMA.lemA h3 β h)
      · rintro rfl
        obtain ⟨hS, hne⟩ := OMA.lemB h3 _ hβ₀
        rw [hS]; exact Set.ncard_pair hne
    rw [hset, Set.ncard_singleton]
  · intro K _ _ h2 hcard hno
    have h3 : (3 : K) ≠ 0 := OMA.three_ne (by omega)
    have hset : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
      ext β
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hno ⟨-2 * β, by linear_combination (-2 : K) * OMA.lemA h3 β h⟩
    rw [hset, Set.ncard_empty]
  · intro K _ h3 β hβ
    exact OMA.lemB h3 β hβ
