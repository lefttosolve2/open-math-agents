import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R2.H2 := by
  intro k B hk h2kB
  classical
  dsimp only
  set D := B.factorial ^ (k + 1)
  have hBpos : 1 ≤ B := by omega
  have hDpos : 0 < D := pow_pos (Nat.factorial_pos B) (k + 1)
  refine ⟨B ^ 2 * D + 1, fun X hX => ?_⟩
  let E := (Finset.Icc 1 X).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ D * t - (i + 1))
  refine ⟨E, ?_, fun t ht i hi p hp hBp hdvd =>
    Finset.mem_filter.mpr ⟨ht, i, hi, p, hp, hBp, hdvd⟩⟩
  let S := Nat.sqrt (X * D)
  let P := (Finset.Ioc B S).filter Nat.Prime
  let bad_i : ℕ → Finset ℕ := fun i =>
    (Finset.Icc 1 X).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ D * t - (i + 1))
  have hsub_u : E ⊆ (Finset.range (k + 1)).biUnion bad_i := by
    intro t ht
    obtain ⟨htI, i, hik, p, hp, hBp, hdvd⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htI, p, hp, hBp, hdvd⟩⟩
  have hBfac_gt : k + 1 < D := by
    have h1 : B ≤ B.factorial := Nat.self_le_factorial B
    have h2 : B ^ 2 ≤ D := by
      calc B ^ 2 ≤ B.factorial ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_right (Nat.factorial_pos B) (by omega)
    nlinarith
  have hcard_i : ∀ i ∈ Finset.range (k + 1), (bad_i i).card ≤ X / B + S := by
    intro i hi
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    let bad_ip : ℕ → Finset ℕ := fun p =>
      (Finset.Icc 1 X).filter (fun t => p ^ 2 ∣ D * t - (i + 1))
    have hsub_p : bad_i i ⊆ P.biUnion bad_ip := by
      intro t ht
      obtain ⟨htI, p, hp, hBp, hdvd⟩ := Finset.mem_filter.mp ht
      have ht_ge : 1 ≤ t := (Finset.mem_Icc.mp htI).1
      have ht_le : t ≤ X := (Finset.mem_Icc.mp htI).2
      have hDt_ge : D ≤ D * t := Nat.le_mul_of_pos_right D ht_ge
      have hpos_val : 0 < D * t - (i + 1) := by omega
      have hDt_le : D * t ≤ X * D := by rw [mul_comm X D]; exact Nat.mul_le_mul_left D ht_le
      have hle_val : D * t - (i + 1) ≤ X * D := by omega
      have hp2_le : p ^ 2 ≤ X * D := (Nat.le_of_dvd hpos_val hdvd).trans hle_val
      have hp_le_S : p ≤ S := Nat.le_sqrt.mpr (by rw [← pow_two]; exact hp2_le)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hp_le_S⟩, hp⟩,
        Finset.mem_filter.mpr ⟨htI, hdvd⟩⟩
    have hcard_p : ∀ p ∈ P, (bad_ip p).card ≤ X / p ^ 2 + 1 := by
      intro p hpP
      obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hpP
      have hBp : B < p := (Finset.mem_Ioc.mp hpI).1
      by_cases hemp : (bad_ip p).Nonempty
      · obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image (bad_ip p) id hemp
        have hnot_pD : ¬ p ∣ D := by
          intro hpD
          have hp_fac : p ∣ B.factorial := hp.dvd_of_dvd_pow hpD
          have hle : p ≤ B := (hp.dvd_factorial).mp hp_fac
          omega
        have hcop : Nat.Coprime (p ^ 2) D := (hp.coprime_iff_not_dvd.mpr hnot_pD).pow_left 2
        have hdiff_dvd : ∀ a ∈ bad_ip p, t₀ ≤ a → p ^ 2 ∣ a - t₀ := by
          intro a ha hle
          obtain ⟨haI, hda⟩ := Finset.mem_filter.mp ha
          obtain ⟨ht₀I, hdt₀⟩ := Finset.mem_filter.mp ht₀
          have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp haI).1
          have ht₀_ge : 1 ≤ t₀ := (Finset.mem_Icc.mp ht₀I).1
          have hsub : p ^ 2 ∣ (D * a - (i + 1)) - (D * t₀ - (i + 1)) := Nat.dvd_sub hda hdt₀
          have heq : (D * a - (i + 1)) - (D * t₀ - (i + 1)) = D * (a - t₀) := by
            have h1 : D * t₀ ≤ D * a := Nat.mul_le_mul_left D hle
            have h2 : i + 1 ≤ D * t₀ := by nlinarith
            have h3 : D * (a - t₀) = D * a - D * t₀ := Nat.mul_sub_left_distrib D a t₀
            omega
          rw [heq] at hsub
          exact hcop.dvd_of_dvd_mul_left hsub
        have hinj : Set.InjOn (fun t => (t - t₀) / p ^ 2) (bad_ip p : Set ℕ) := by
          intro a ha b hb heq
          have ha0 : t₀ ≤ a := hmin a ha
          have hb0 : t₀ ≤ b := hmin b hb
          have ha_eq : a - t₀ = p ^ 2 * ((a - t₀) / p ^ 2) := (Nat.mul_div_cancel' (hdiff_dvd a ha ha0)).symm
          have hb_eq : b - t₀ = p ^ 2 * ((b - t₀) / p ^ 2) := (Nat.mul_div_cancel' (hdiff_dvd b hb hb0)).symm
          dsimp at heq
          rw [heq] at ha_eq
          omega
        have hmaps : (bad_ip p).image (fun t => (t - t₀) / p ^ 2) ⊆ Finset.range (X / p ^ 2 + 1) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
          have htX : t ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
          have hle : (t - t₀) / p ^ 2 ≤ X / p ^ 2 := Nat.div_le_div_right (by omega)
          exact Finset.mem_range.mpr (by omega)
        calc (bad_ip p).card = ((bad_ip p).image (fun t => (t - t₀) / p ^ 2)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (X / p ^ 2 + 1)).card := Finset.card_le_card hmaps
          _ = X / p ^ 2 + 1 := Finset.card_range _
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp]
    have hsum_le : (bad_i i).card ≤ ∑ p ∈ P, (X / p ^ 2 + 1) :=
      (Finset.card_le_card hsub_p).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard_p))
    have hPcard : P.card ≤ S :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    have hsum_div : ∑ p ∈ P, X / p ^ 2 ≤ X / B := by
      have htele : ∑ n ∈ Finset.Ioc B S, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / (B : ℝ) := by
        by_cases hBS : B ≤ S
        · have hIoc : Finset.Ioc B S = (Finset.range (S - B)).image (fun j => B + 1 + j) := by
            ext n; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨n - (B + 1), by omega, by omega⟩
            · rintro ⟨j, hj, rfl⟩; omega
          rw [hIoc, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
          have hsum_eq : ∑ j ∈ Finset.range (S - B),
              ((1 : ℝ) / (((B + 1 + j : ℕ) : ℝ) - 1) - 1 / ((B + 1 + j : ℕ) : ℝ)) =
              1 / (B : ℝ) - 1 / ((B + (S - B) : ℕ) : ℝ) := by
            induction (S - B) with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, ihm]
              push_cast; ring
          rw [hsum_eq]
          have : (0 : ℝ) ≤ 1 / ((B + (S - B) : ℕ) : ℝ) := by positivity
          linarith
        · have hemp : Finset.Ioc B S = ∅ := Finset.Ioc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]; positivity
      have hR : ((∑ p ∈ P, X / p ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (B : ℝ) := by
        have h1 : ((∑ p ∈ P, X / p ^ 2 : ℕ) : ℝ) ≤ ∑ p ∈ P, (X : ℝ) / (p : ℝ) ^ 2 := by
          push_cast
          apply Finset.sum_le_sum
          intro p hp
          have hppos : (0 : ℝ) < (p : ℝ) ^ 2 := by
            have := (Finset.mem_filter.mp hp).2.pos; positivity
          rw [le_div_iff₀ hppos]
          exact_mod_cast Nat.div_mul_le_self X (p ^ 2)
        have h2 : ∑ p ∈ P, (X : ℝ) / (p : ℝ) ^ 2 ≤
            ∑ n ∈ Finset.Ioc B S, (X : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          have hsubI : P ⊆ Finset.Ioc B S := Finset.filter_subset _ _
          have hterm : ∀ n ∈ Finset.Ioc B S,
              (X : ℝ) / (n : ℝ) ^ 2 ≤ (X : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            intro n hn
            have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
            have hne2 : (n : ℝ) ≠ 0 := by linarith
            have h1' : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
              field_simp; ring
            rw [h1', mul_one_div]
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by nlinarith) (by nlinarith)
          calc ∑ p ∈ P, (X : ℝ) / (p : ℝ) ^ 2
              ≤ ∑ n ∈ Finset.Ioc B S, (X : ℝ) / (n : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => by positivity)
            _ ≤ ∑ n ∈ Finset.Ioc B S, (X : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
                Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at h2
        have h3 := mul_le_mul_of_nonneg_left htele (Nat.cast_nonneg X)
        rw [mul_one_div] at h3
        linarith
      have hB_posR : (0 : ℝ) < (B : ℝ) := by positivity
      have hmulR : ((∑ p ∈ P, X / p ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (X : ℝ) :=
        (le_div_iff₀ hB_posR).mp hR
      have hmulN : (∑ p ∈ P, X / p ^ 2) * B ≤ X := by exact_mod_cast hmulR
      exact (Nat.le_div_iff_mul_le hBpos).mpr hmulN
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    omega
  have hEcard : E.card ≤ (k + 1) * (X / B + S) := by
    calc E.card ≤ ((Finset.range (k + 1)).biUnion bad_i).card := Finset.card_le_card hsub_u
      _ ≤ ∑ i ∈ Finset.range (k + 1), (bad_i i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (X / B + S) := Finset.sum_le_sum hcard_i
      _ = (k + 1) * (X / B + S) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hBS_le : B * S ≤ X := by
    have h1 : (B * S) ^ 2 ≤ X ^ 2 := by
      have hS2 : S ^ 2 ≤ X * D := by rw [pow_two]; exact Nat.sqrt_le (X * D)
      have hB2D : B ^ 2 * D ≤ X := by omega
      calc (B * S) ^ 2 = B ^ 2 * S ^ 2 := by ring
        _ ≤ B ^ 2 * (X * D) := Nat.mul_le_mul_left _ hS2
        _ = (B ^ 2 * D) * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right X hB2D
        _ = X ^ 2 := by ring
    nlinarith
  have hBX : B * (X / B) ≤ X := Nat.mul_div_le X B
  calc B * E.card ≤ B * ((k + 1) * (X / B + S)) := Nat.mul_le_mul_left B hEcard
    _ = (k + 1) * (B * (X / B) + B * S) := by ring
    _ ≤ (k + 1) * (X + X) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (k + 1) * X := by ring
