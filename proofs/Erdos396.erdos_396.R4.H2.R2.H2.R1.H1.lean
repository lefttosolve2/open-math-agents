import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1

/-! For each prime p > B, gcd(p^2, (B!)^(k+1)) = 1, so t ↦ t / p^2 is injective on the
indices t < T where p^2 | (M*(t+1) - 1) - i, bounding the filtered count by T / p^2 + 1. -/

open Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1.H1 := by
  intro k B Y T hB
  dsimp only
  set M := B.factorial ^ (k + 1)
  set P := (Ioc B Y).filter Nat.Prime
  have hM_ge : k + 2 ≤ M := by
    have hfac : B ≤ B.factorial := Nat.self_le_factorial B
    have hpow : B.factorial ≤ B.factorial ^ (k + 1) :=
      Nat.le_self_pow (by omega) B.factorial
    omega
  have hsub : ((range T).filter fun t =>
      ∃ p ∈ P, ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      P.biUnion (fun p => (range (k + 1)).biUnion (fun i =>
        (range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))) := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨htT, p, hpP, i, hik, hdvd⟩ := ht
    rw [mem_biUnion]
    refine ⟨p, hpP, ?_⟩
    rw [mem_biUnion]
    exact ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨htT, hdvd⟩⟩
  have hbound : ∀ p ∈ P, ∀ i ∈ range (k + 1),
      ((range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤ T / p ^ 2 + 1 := by
    intro p hpP i hi
    have hp_prime : p.Prime := (mem_filter.mp hpP).2
    have hBp : B < p := (mem_Ioc.mp (mem_filter.mp hpP).1).1
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hnotdvd : ¬ p ∣ B.factorial := by
      rw [hp_prime.dvd_factorial]
      omega
    have hcop_p : Nat.Coprime p B.factorial :=
      hp_prime.coprime_iff_not_dvd.mpr hnotdvd
    have hcop : Nat.Coprime (p ^ 2) M := (hcop_p.pow_left 2).pow_right (k + 1)
    have hp2_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
    set S := (range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)
    have himg : S.image (fun t => t / p ^ 2) ⊆ range (T / p ^ 2 + 1) := by
      intro q hq
      obtain ⟨t, htS, rfl⟩ := mem_image.mp hq
      have htT : t < T := mem_range.mp (mem_filter.mp htS).1
      rw [mem_range]
      have := Nat.div_le_div_right (c := p ^ 2) htT.le
      omega
    have hinj : Set.InjOn (fun t => t / p ^ 2) (S : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ hdiv_eq
      dsimp only at hdiv_eq
      have hd₁ : p ^ 2 ∣ (M * (t₁ + 1) - 1) - i := (mem_filter.mp ht₁).2
      have hd₂ : p ^ 2 ∣ (M * (t₂ + 1) - 1) - i := (mem_filter.mp ht₂).2
      have hge1 : i + 1 ≤ M * (t₁ + 1) := by nlinarith
      have hge2 : i + 1 ≤ M * (t₂ + 1) := by nlinarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (M * (t₂ + 1) - 1) - i - ((M * (t₁ + 1) - 1) - i) = M * (t₂ - t₁) := by
          have : M * (t₁ + 1) + M * (t₂ - t₁) = M * (t₂ + 1) := by
            rw [← mul_add]; congr 1; omega
          omega
        have hd_diff : p ^ 2 ∣ M * (t₂ - t₁) := by
          rw [← hdiff]
          exact Nat.dvd_sub hd₂ hd₁
        have hd_t : p ^ 2 ∣ t₂ - t₁ := hcop.dvd_of_dvd_mul_left hd_diff
        obtain ⟨q, hq⟩ := hd_t
        have hq_pos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have ht2_eq : t₂ = t₁ + p ^ 2 * q := by omega
        have hlt_div : t₁ / p ^ 2 < t₂ / p ^ 2 := by
          rw [ht2_eq, Nat.add_mul_div_left t₁ q hp2_pos]
          omega
        omega
      · have hdiff : (M * (t₁ + 1) - 1) - i - ((M * (t₂ + 1) - 1) - i) = M * (t₁ - t₂) := by
          have : M * (t₂ + 1) + M * (t₁ - t₂) = M * (t₁ + 1) := by
            rw [← mul_add]; congr 1; omega
          omega
        have hd_diff : p ^ 2 ∣ M * (t₁ - t₂) := by
          rw [← hdiff]
          exact Nat.dvd_sub hd₁ hd₂
        have hd_t : p ^ 2 ∣ t₁ - t₂ := hcop.dvd_of_dvd_mul_left hd_diff
        obtain ⟨q, hq⟩ := hd_t
        have hq_pos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        have ht1_eq : t₁ = t₂ + p ^ 2 * q := by omega
        have hlt_div : t₂ / p ^ 2 < t₁ / p ^ 2 := by
          rw [ht1_eq, Nat.add_mul_div_left t₂ q hp2_pos]
          omega
        omega
    calc S.card = (S.image (fun t => t / p ^ 2)).card := (card_image_of_injOn hinj).symm
      _ ≤ (range (T / p ^ 2 + 1)).card := card_le_card himg
      _ = T / p ^ 2 + 1 := card_range _
  calc ((range T).filter fun t =>
        ∃ p ∈ P, ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i).card
      ≤ (P.biUnion (fun p => (range (k + 1)).biUnion (fun i =>
          (range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)))).card := card_le_card hsub
    _ ≤ ∑ p ∈ P, ((range (k + 1)).biUnion (fun i =>
          (range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card := card_biUnion_le
    _ ≤ ∑ p ∈ P, ∑ i ∈ range (k + 1),
          ((range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
        sum_le_sum fun p _ => card_biUnion_le
    _ ≤ ∑ p ∈ P, ∑ _i ∈ range (k + 1), (T / p ^ 2 + 1) :=
        sum_le_sum fun p hp => sum_le_sum fun i hi => hbound p hp i hi
    _ = ∑ p ∈ P, (k + 1) * (T / p ^ 2 + 1) := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_const, card_range, smul_eq_mul]
    _ = (k + 1) * ∑ p ∈ P, (T / p ^ 2 + 1) := (mul_sum P _ (k + 1)).symm
