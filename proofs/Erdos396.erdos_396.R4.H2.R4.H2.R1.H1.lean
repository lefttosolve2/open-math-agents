import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R1.H1 := by
  intro k B D N hkB hDpos
  classical
  have hBpos : 1 ≤ B := by omega
  let S := Nat.sqrt (N * D)
  let P := (Finset.Ioc B S).filter Nat.Prime
  let bad_i : ℕ → Finset ℕ := fun i =>
    (Finset.Icc (k + 2) N).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ t * D - 1 - i)
  have hsub_u : ((Finset.Icc (k + 2) N).filter (fun t =>
      ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧ p ^ 2 ∣ t * D - 1 - i)) ⊆
      (Finset.range (k + 1)).biUnion bad_i := by
    intro t ht
    obtain ⟨htI, p, i, hp, hBp, hik, hdvd⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htI, p, hp, hBp, hdvd⟩⟩
  have hcard_i : ∀ i ∈ Finset.range (k + 1), (bad_i i).card ≤ N / B + S := by
    intro i hi
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    let bad_ip : ℕ → Finset ℕ := fun p =>
      (Finset.Icc (k + 2) N).filter (fun t => p ^ 2 ∣ t * D - 1 - i)
    have hsub_p : bad_i i ⊆ P.biUnion bad_ip := by
      intro t ht
      obtain ⟨htI, p, hp, hBp, hdvd⟩ := Finset.mem_filter.mp ht
      have ht_ge : k + 2 ≤ t := (Finset.mem_Icc.mp htI).1
      have ht_le : t ≤ N := (Finset.mem_Icc.mp htI).2
      have htD : t ≤ t * D := Nat.le_mul_of_pos_right t hDpos
      have hpos_val : 0 < t * D - 1 - i := by omega
      have hle_val : t * D - 1 - i ≤ N * D := by have := Nat.mul_le_mul_right D ht_le; omega
      have hp2_le : p ^ 2 ≤ N * D := (Nat.le_of_dvd hpos_val hdvd).trans hle_val
      have hp_le_S : p ≤ S := Nat.le_sqrt.mpr (by rw [← pow_two]; exact hp2_le)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hp_le_S⟩, hp⟩,
        Finset.mem_filter.mpr ⟨htI, hdvd⟩⟩
    have hcard_p : ∀ p ∈ P, (bad_ip p).card ≤ N / p ^ 2 + 1 := by
      intro p hpP
      obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hpP
      have hBp : B < p := (Finset.mem_Ioc.mp hpI).1
      by_cases hemp : (bad_ip p).Nonempty
      · obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image (bad_ip p) id hemp
        have hnot_pD : ¬ p ∣ D := by
          intro hpD
          obtain ⟨ht₀I, hd0⟩ := Finset.mem_filter.mp ht₀
          have ht₀_ge : k + 2 ≤ t₀ := (Finset.mem_Icc.mp ht₀I).1
          have hp_dvd_val : p ∣ t₀ * D - 1 - i := (dvd_pow_self p (by norm_num)).trans hd0
          have hp_dvd_tD : p ∣ t₀ * D := dvd_mul_of_dvd_right hpD t₀
          have ht0D : t₀ ≤ t₀ * D := Nat.le_mul_of_pos_right t₀ hDpos
          have heq : (t₀ * D - 1 - i) + (i + 1) = t₀ * D := by omega
          have hp_dvd_i1 : p ∣ i + 1 := (Nat.dvd_add_right hp_dvd_val).mp (heq.symm ▸ hp_dvd_tD)
          have := Nat.le_of_dvd (by omega) hp_dvd_i1
          omega
        have hcop : Nat.Coprime (p ^ 2) D := (hp.coprime_iff_not_dvd.mpr hnot_pD).pow_left 2
        have hdiff_dvd : ∀ a ∈ bad_ip p, t₀ ≤ a → p ^ 2 ∣ a - t₀ := by
          intro a ha hle
          obtain ⟨haI, hda⟩ := Finset.mem_filter.mp ha
          obtain ⟨ht₀I, hdt₀⟩ := Finset.mem_filter.mp ht₀
          have ha_ge : k + 2 ≤ a := (Finset.mem_Icc.mp haI).1
          have ht₀_ge : k + 2 ≤ t₀ := (Finset.mem_Icc.mp ht₀I).1
          have hsub : p ^ 2 ∣ (a * D - 1 - i) - (t₀ * D - 1 - i) := Nat.dvd_sub hda hdt₀
          have heq : (a * D - 1 - i) - (t₀ * D - 1 - i) = (a - t₀) * D := by
            have h1 : t₀ * D ≤ a * D := Nat.mul_le_mul_right D hle
            have ht0D : t₀ ≤ t₀ * D := Nat.le_mul_of_pos_right t₀ hDpos
            have h2 : i + 1 ≤ t₀ * D := by omega
            have h3 : (a - t₀) * D = a * D - t₀ * D := Nat.sub_mul a t₀ D
            omega
          rw [heq] at hsub
          exact hcop.dvd_of_dvd_mul_right hsub
        have hinj : Set.InjOn (fun t => (t - t₀) / p ^ 2) (bad_ip p : Set ℕ) := by
          intro a ha b hb heq
          have ha0 : t₀ ≤ a := hmin a ha
          have hb0 : t₀ ≤ b := hmin b hb
          have ha_eq : a - t₀ = p ^ 2 * ((a - t₀) / p ^ 2) := (Nat.mul_div_cancel' (hdiff_dvd a ha ha0)).symm
          have hb_eq : b - t₀ = p ^ 2 * ((b - t₀) / p ^ 2) := (Nat.mul_div_cancel' (hdiff_dvd b hb hb0)).symm
          dsimp at heq
          rw [heq] at ha_eq
          omega
        have hmaps : (bad_ip p).image (fun t => (t - t₀) / p ^ 2) ⊆ Finset.range (N / p ^ 2 + 1) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
          have htN : t ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
          have hle : (t - t₀) / p ^ 2 ≤ N / p ^ 2 := Nat.div_le_div_right (by omega)
          exact Finset.mem_range.mpr (by omega)
        calc (bad_ip p).card = ((bad_ip p).image (fun t => (t - t₀) / p ^ 2)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (N / p ^ 2 + 1)).card := Finset.card_le_card hmaps
          _ = N / p ^ 2 + 1 := Finset.card_range _
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp]
    have hsum_le : (bad_i i).card ≤ ∑ p ∈ P, (N / p ^ 2 + 1) :=
      (Finset.card_le_card hsub_p).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard_p))
    have hPcard : P.card ≤ S :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    have hsum_div : ∑ p ∈ P, N / p ^ 2 ≤ N / B := by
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
      have hR : ((∑ p ∈ P, N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (B : ℝ) := by
        have h1 : ((∑ p ∈ P, N / p ^ 2 : ℕ) : ℝ) ≤ ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 := by
          push_cast
          apply Finset.sum_le_sum
          intro p hp
          have hppos : (0 : ℝ) < (p : ℝ) ^ 2 := by
            have := (Finset.mem_filter.mp hp).2.pos; positivity
          rw [le_div_iff₀ hppos]
          exact_mod_cast Nat.div_mul_le_self N (p ^ 2)
        have h2 : ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 ≤
            ∑ n ∈ Finset.Ioc B S, (N : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          have hsubI : P ⊆ Finset.Ioc B S := Finset.filter_subset _ _
          have hterm : ∀ n ∈ Finset.Ioc B S,
              (N : ℝ) / (n : ℝ) ^ 2 ≤ (N : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            intro n hn
            have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
            have hne2 : (n : ℝ) ≠ 0 := by linarith
            have h1' : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
              field_simp; ring
            rw [h1', mul_one_div]
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by nlinarith) (by nlinarith)
          calc ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2
              ≤ ∑ n ∈ Finset.Ioc B S, (N : ℝ) / (n : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => by positivity)
            _ ≤ ∑ n ∈ Finset.Ioc B S, (N : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
                Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at h2
        have h3 := mul_le_mul_of_nonneg_left htele (Nat.cast_nonneg N)
        rw [mul_one_div] at h3
        linarith
      have hB_posR : (0 : ℝ) < (B : ℝ) := by positivity
      have hmulR : ((∑ p ∈ P, N / p ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (N : ℝ) :=
        (le_div_iff₀ hB_posR).mp hR
      have hmulN : (∑ p ∈ P, N / p ^ 2) * B ≤ N := by exact_mod_cast hmulR
      exact (Nat.le_div_iff_mul_le hBpos).mpr hmulN
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    omega
  calc ((Finset.Icc (k + 2) N).filter (fun t =>
        ∃ p i : ℕ, p.Prime ∧ B < p ∧ i ≤ k ∧ p ^ 2 ∣ t * D - 1 - i)).card
      ≤ ((Finset.range (k + 1)).biUnion bad_i).card := Finset.card_le_card hsub_u
    _ ≤ ∑ i ∈ Finset.range (k + 1), (bad_i i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (k + 1), (N / B + S) := Finset.sum_le_sum hcard_i
    _ = (k + 1) * (N / B + S) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
