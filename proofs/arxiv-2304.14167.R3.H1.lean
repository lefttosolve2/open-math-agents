import OMAReductions.R_arxiv_2304_14167_R3

namespace OMA.P_arxiv_2304_14167_R3_H1

noncomputable def chi (X T : Finset ℕ) : ℝ := ∏ t ∈ T, (if t ∈ X then (-1 : ℝ) else 1)

lemma chi_mul (X Y T : Finset ℕ) : chi X T * chi Y T = chi (symmDiff X Y) T := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases hx : t ∈ X <;> by_cases hy : t ∈ Y <;> simp [Finset.mem_symmDiff, hx, hy]

lemma chi_empty (T : Finset ℕ) : chi ∅ T = 1 := by
  simp [chi]

lemma chi_sdiff {U S T : Finset ℕ} (hT : T ⊆ U) :
    chi (U \ S) T = (-1 : ℝ) ^ (T \ S).card := by
  unfold chi
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hx, _, hxS⟩
    exact ⟨hx, hxS⟩
  · rintro ⟨hx, hxS⟩
    exact ⟨hx, hT hx, hxS⟩

lemma sum_chi (U X : Finset ℕ) :
    ∑ T ∈ U.powerset, chi X T = if X ∩ U = ∅ then (2 : ℝ) ^ U.card else 0 := by
  unfold chi
  rw [← Finset.prod_one_add]
  split_ifs with h
  · rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiX : i ∉ X := by
      intro hx
      have hmem : i ∈ X ∩ U := Finset.mem_inter.mpr ⟨hx, hi⟩
      simp [h] at hmem
    rw [if_neg hiX]
    norm_num
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [Finset.mem_inter] at hu
    refine Finset.prod_eq_zero hu.2 ?_
    rw [if_pos hu.1]
    norm_num

lemma key (U : Finset ℕ) (𝓕 : Finset (Finset ℕ)) (E : Finset ℕ) :
    ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 * chi E T =
      ∑ A ∈ 𝓕, ∑ B ∈ 𝓕,
        (if symmDiff (symmDiff A B) E ∩ U = ∅ then (2 : ℝ) ^ U.card else 0) := by
  have h1 : ∀ T : Finset ℕ, (∑ A ∈ 𝓕, chi A T) ^ 2 * chi E T =
      ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, chi (symmDiff (symmDiff A B) E) T := by
    intro T
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [chi_mul, chi_mul]
  calc ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 * chi E T
      = ∑ T ∈ U.powerset, ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, chi (symmDiff (symmDiff A B) E) T :=
        Finset.sum_congr rfl fun T _ => h1 T
    _ = ∑ A ∈ 𝓕, ∑ T ∈ U.powerset, ∑ B ∈ 𝓕, chi (symmDiff (symmDiff A B) E) T :=
        Finset.sum_comm
    _ = ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, ∑ T ∈ U.powerset, chi (symmDiff (symmDiff A B) E) T :=
        Finset.sum_congr rfl fun A _ => Finset.sum_comm
    _ = ∑ A ∈ 𝓕, ∑ B ∈ 𝓕,
          (if symmDiff (symmDiff A B) E ∩ U = ∅ then (2 : ℝ) ^ U.card else 0) :=
        Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => sum_chi U _

lemma twist_iff {U A B E : Finset ℕ} (hA : A ⊆ U) (hB : B ⊆ U) (hE : E ⊆ U) :
    symmDiff (symmDiff A B) E ∩ U = ∅ ↔ symmDiff A B = E := by
  have hsub : symmDiff (symmDiff A B) E ⊆ U := by
    intro x hx
    simp only [Finset.mem_symmDiff] at hx
    rcases hx with ⟨(⟨h, _⟩ | ⟨h, _⟩), _⟩ | ⟨h, _⟩
    · exact hA h
    · exact hB h
    · exact hE h
  rw [Finset.inter_eq_left.mpr hsub, ← Finset.bot_eq_empty, symmDiff_eq_bot]

theorem bound (n : ℕ) (U : Finset ℕ) (hUcard : U.card = n) (𝓕 : Finset (Finset ℕ))
    (hsub : ∀ A ∈ 𝓕, A ⊆ U)
    (hsi : OMA.S_arxiv_2304_14167.SumIntersecting 𝓕) (w : Finset ℕ → ℝ)
    (hwsf : ∀ S ∈ U.powerset, w S ≠ 0 → ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hw1 : ∑ S ∈ U.powerset, w S = 1)
    (hwT : ∀ T ∈ U.powerset, T.Nonempty →
      -(1 : ℝ) / 3 ≤ ∑ S ∈ U.powerset, w S * (-1 : ℝ) ^ (T \ S).card) :
    4 * 𝓕.card ≤ 2 ^ n := by
  have hF0 : (∑ A ∈ 𝓕, chi A ∅) = (𝓕.card : ℝ) := by
    simp [chi]
  have hpars : ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 = (2 : ℝ) ^ n * (𝓕.card : ℝ) := by
    have hk := key U 𝓕 ∅
    simp only [chi_empty, mul_one] at hk
    rw [hk]
    have hrow : ∀ A ∈ 𝓕, ∑ B ∈ 𝓕,
        (if symmDiff (symmDiff A B) ∅ ∩ U = ∅ then (2 : ℝ) ^ U.card else 0) = (2 : ℝ) ^ n := by
      intro A hA
      have hterm : ∀ B ∈ 𝓕,
          (if symmDiff (symmDiff A B) ∅ ∩ U = ∅ then (2 : ℝ) ^ U.card else 0) =
            if A = B then (2 : ℝ) ^ n else 0 := by
        intro B hB
        have hiff : symmDiff (symmDiff A B) ∅ ∩ U = ∅ ↔ A = B := by
          rw [twist_iff (hsub A hA) (hsub B hB) (Finset.empty_subset U),
            ← Finset.bot_eq_empty, symmDiff_eq_bot]
        by_cases hAB : A = B
        · rw [if_pos (hiff.mpr hAB), if_pos hAB, hUcard]
        · rw [if_neg (fun h => hAB (hiff.mp h)), if_neg hAB]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hA]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hvan : ∀ S ∈ U.powerset,
      w S * ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 * (-1 : ℝ) ^ (T \ S).card = 0 := by
    intro S hS
    by_cases hwS : w S = 0
    · rw [hwS, zero_mul]
    · have hsum : ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 * (-1 : ℝ) ^ (T \ S).card = 0 := by
        have hrew : ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 * (-1 : ℝ) ^ (T \ S).card =
            ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 * chi (U \ S) T := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [chi_sdiff (Finset.mem_powerset.mp hT)]
        rw [hrew, key U 𝓕 (U \ S)]
        refine Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun B hB => ?_
        rw [if_neg]
        rw [twist_iff (hsub A hA) (hsub B hB) Finset.sdiff_subset]
        intro hAB
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hsi A hA B hB
        have hmem : ∀ v ∈ A ∩ B, v ∈ S := by
          intro v hv
          rw [Finset.mem_inter] at hv
          by_contra hvS
          have hvU : v ∈ U \ S := Finset.mem_sdiff.mpr ⟨hsub A hA hv.1, hvS⟩
          rw [← hAB, Finset.mem_symmDiff] at hvU
          rcases hvU with ⟨_, h⟩ | ⟨_, h⟩
          · exact h hv.2
          · exact h hv.1
        have hfree := hwsf S hS hwS x (hmem x hx) y (hmem y hy)
        rw [hxyz] at hfree
        exact hfree (hmem z hz)
      rw [hsum, mul_zero]
  have hzero : ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 *
      (∑ S ∈ U.powerset, w S * (-1 : ℝ) ^ (T \ S).card) = 0 := by
    calc ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 *
          (∑ S ∈ U.powerset, w S * (-1 : ℝ) ^ (T \ S).card)
        = ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
            w S * ((∑ A ∈ 𝓕, chi A T) ^ 2 * (-1 : ℝ) ^ (T \ S).card) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
      _ = ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
            w S * ((∑ A ∈ 𝓕, chi A T) ^ 2 * (-1 : ℝ) ^ (T \ S).card) := Finset.sum_comm
      _ = ∑ S ∈ U.powerset,
            w S * ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 * (-1 : ℝ) ^ (T \ S).card := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero hvan
  have hlow : ∑ T ∈ U.powerset, ((∑ A ∈ 𝓕, chi A T) ^ 2 * (-(1 : ℝ) / 3) +
      (if T = ∅ then (4 : ℝ) / 3 * (𝓕.card : ℝ) ^ 2 else 0)) ≤
      ∑ T ∈ U.powerset, (∑ A ∈ 𝓕, chi A T) ^ 2 *
        (∑ S ∈ U.powerset, w S * (-1 : ℝ) ^ (T \ S).card) := by
    refine Finset.sum_le_sum fun T hT => ?_
    by_cases hTe : T = ∅
    · subst hTe
      have hone : ∑ S ∈ U.powerset, w S * (-1 : ℝ) ^ ((∅ : Finset ℕ) \ S).card = 1 := by
        simp [hw1]
      rw [if_pos rfl, hF0, hone]
      apply le_of_eq
      ring
    · rw [if_neg hTe, add_zero]
      exact mul_le_mul_of_nonneg_left
        (hwT T hT (Finset.nonempty_iff_ne_empty.mpr hTe)) (sq_nonneg _)
  rw [hzero, Finset.sum_add_distrib, ← Finset.sum_mul, hpars, Finset.sum_ite_eq',
    if_pos (Finset.empty_mem_powerset U)] at hlow
  have hfinal : (4 : ℝ) * (𝓕.card : ℝ) ≤ (2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos 𝓕.card with h0 | hpos
    · rw [h0]
      simp
    · have hcp : (0 : ℝ) < (𝓕.card : ℝ) := by exact_mod_cast hpos
      have h2 : (𝓕.card : ℝ) * ((4 : ℝ) * (𝓕.card : ℝ)) ≤ (𝓕.card : ℝ) * (2 : ℝ) ^ n := by
        nlinarith [hlow]
      exact le_of_mul_le_mul_left h2 hcp
  exact_mod_cast hfinal

end OMA.P_arxiv_2304_14167_R3_H1

theorem OMA.solution : OMA.R_arxiv_2304_14167_R3.H1 := by
  intro n 𝓕 hsub hsi hw
  obtain ⟨w, _, hwsf, hw1, hwT⟩ := hw
  exact OMA.P_arxiv_2304_14167_R3_H1.bound n (Finset.Icc 1 n) (by simp) 𝓕 hsub hsi w hwsf hw1 hwT
