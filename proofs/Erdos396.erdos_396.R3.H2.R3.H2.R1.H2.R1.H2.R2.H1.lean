import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R2.H1
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro k B T hB
  set M := B.factorial ^ (k + 1)
  have hMpos : 0 < M := pow_pos (Nat.factorial_pos B) _
  let bad_i : ℕ → Finset ℕ := fun i =>
    (Finset.range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)
  have hsub_bi : (Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      (Finset.range (k + 1)).biUnion bad_i := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htT, p, hp, hBp, i, hik, hdvd⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨htT, p, hp, hBp, hdvd⟩⟩
  have hcard_i : ∀ i ≤ k, (bad_i i).card ≤ T / B + Nat.sqrt (M * T) + 1 := by
    intro i hik
    set S := Nat.sqrt (M * T)
    let P : Finset ℕ := (Finset.Ioc B S).filter Nat.Prime
    let bad_ip : ℕ → Finset ℕ := fun p =>
      (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)
    have hsub_p : bad_i i ⊆ P.biUnion bad_ip := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT, p, hp, hBp, hdvd⟩
      have ht_lt : t < T := Finset.mem_range.mp htT
      have hpos_val : 0 < (M * (t + 1) - 1) - i := by
        have hB2 : 2 * k + 2 ≤ B := hB
        have hfac : B ≤ B.factorial := Nat.self_le_factorial B
        have hMge : B ≤ M := le_trans hfac (Nat.le_self_pow (by omega) _)
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        omega
      have hp2_le : p ^ 2 ≤ M * T := by
        have h1 : p ^ 2 ≤ (M * (t + 1) - 1) - i := Nat.le_of_dvd hpos_val hdvd
        have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
        omega
      have hp_le_S : p ≤ S := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hp_le_S⟩, hp⟩,
        Finset.mem_filter.mpr ⟨htT, hdvd⟩⟩
    have hcard_p : ∀ p ∈ P, (bad_ip p).card ≤ T / p ^ 2 + 1 := by
      intro p hpP
      rcases Finset.mem_filter.mp hpP with ⟨hIoc, hp⟩
      have hBp : B < p := (Finset.mem_Ioc.mp hIoc).1
      have hcop_M : Nat.Coprime (p ^ 2) M := by
        refine Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right (k + 1) ?_)
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by
          have := (hp.dvd_factorial).mp hd; omega)
      -- Any two t1, t2 in bad_ip p satisfy p^2 | M * (t2 - t1), hence p^2 | t2 - t1!
      have hdiff_dvd : ∀ t₁ ∈ bad_ip p, ∀ t₂ ∈ bad_ip p, t₁ ≤ t₂ → p ^ 2 ∣ t₂ - t₁ := by
        intro t₁ ht₁ t₂ ht₂ hle
        have hd1 : p ^ 2 ∣ (M * (t₁ + 1) - 1) - i := (Finset.mem_filter.mp ht₁).2
        have hd2 : p ^ 2 ∣ (M * (t₂ + 1) - 1) - i := (Finset.mem_filter.mp ht₂).2
        have hMge : i + 1 ≤ M * (t₁ + 1) := by
          have hfac : B ≤ B.factorial := Nat.self_le_factorial B
          have hMgeB : B ≤ M := le_trans hfac (Nat.le_self_pow (by omega) _)
          have : M ≤ M * (t₁ + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t₁)
          omega
        have hsub : ((M * (t₂ + 1) - 1) - i) - ((M * (t₁ + 1) - 1) - i) = M * (t₂ - t₁) := by
          have h1 : M * (t₁ + 1) ≤ M * (t₂ + 1) := Nat.mul_le_mul_left M (by omega)
          have h2 : M * (t₂ + 1) - M * (t₁ + 1) = M * (t₂ - t₁) := by
            rw [← Nat.mul_sub]; congr 1; omega
          omega
        have hdM : p ^ 2 ∣ M * (t₂ - t₁) := hsub ▸ Nat.dvd_sub hd2 hd1
        exact hcop_M.dvd_of_dvd_mul_left hdM
      by_cases hemp : (bad_ip p).Nonempty
      · obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image (bad_ip p) id hemp
        have hinj : Set.InjOn (fun t => (t - t₀) / p ^ 2) (bad_ip p : Set ℕ) := by
          intro a ha b hb heq
          have ha0 : t₀ ≤ a := hmin a ha
          have hb0 : t₀ ≤ b := hmin b hb
          have hda : p ^ 2 ∣ a - t₀ := hdiff_dvd t₀ ht₀ a ha ha0
          have hdb : p ^ 2 ∣ b - t₀ := hdiff_dvd t₀ ht₀ b hb hb0
          have ha_eq : a - t₀ = p ^ 2 * ((a - t₀) / p ^ 2) := (Nat.mul_div_cancel' hda).symm
          have hb_eq : b - t₀ = p ^ 2 * ((b - t₀) / p ^ 2) := (Nat.mul_div_cancel' hdb).symm
          dsimp at heq
          rw [heq] at ha_eq
          omega
        have hmaps : (bad_ip p).image (fun t => (t - t₀) / p ^ 2) ⊆ Finset.range (T / p ^ 2 + 1) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
          have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
          have hle : (t - t₀) / p ^ 2 ≤ T / p ^ 2 := Nat.div_le_div_right (by omega)
          exact Finset.mem_range.mpr (by omega)
        calc
          (bad_ip p).card = ((bad_ip p).image (fun t => (t - t₀) / p ^ 2)).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (T / p ^ 2 + 1)).card := Finset.card_le_card hmaps
          _ = T / p ^ 2 + 1 := Finset.card_range _
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp]
    -- Sum (T / p^2 + 1) over p in P ⊆ Ioc B S
    have hsum_le : (bad_i i).card ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := by
      calc
        (bad_i i).card ≤ (P.biUnion bad_ip).card := Finset.card_le_card hsub_p
        _ ≤ ∑ p ∈ P, (bad_ip p).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := Finset.sum_le_sum hcard_p
    have hPcard : P.card ≤ S := by
      calc P.card ≤ (Finset.Ioc B S).card := Finset.card_filter_le _ _
        _ = S - B := Nat.card_Ioc B S
        _ ≤ S := Nat.sub_le S B
    -- Bound sum_{p in P} T / p^2 ≤ T / B using telescoping sum_{n in Ioc B S} 1/(n*(n-1)) <= 1/B!
    have hsum_div : ∑ p ∈ P, T / p ^ 2 ≤ T / B := by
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
              push_cast
              ring
          rw [hsum_eq]
          have : (0 : ℝ) ≤ 1 / ((B + (S - B) : ℕ) : ℝ) := by positivity
          linarith
        · have hempty : Finset.Ioc B S = ∅ := Finset.Ioc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          positivity
      have hreal : ((∑ p ∈ P, T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / (B : ℝ) := by
        have h1 : ((∑ p ∈ P, T / p ^ 2 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Ioc B S, (T : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          rw [Nat.cast_sum]
          have hPsub : P ⊆ Finset.Ioc B S := Finset.filter_subset _ _
          have h2 : ∑ p ∈ P, ((T / p ^ 2 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Ioc B S, ((T / n ^ 2 : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => Nat.cast_nonneg _)
          refine h2.trans (Finset.sum_le_sum fun n hn => ?_)
          have hnB : B < n := (Finset.mem_Ioc.mp hn).1
          have hn2 : 2 ≤ n := by omega
          have hdivR : ((T / n ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / ((n : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self T (n ^ 2)
          have hinv : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              linarith
            have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
              field_simp [hn_pos.ne', hn1_pos.ne']; ring
            rw [hdiff]
            refine one_div_le_one_div_of_le (by positivity) ?_
            nlinarith
          calc
            ((T / n ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / (n : ℝ) ^ 2 := hdivR
            _ = (T : ℝ) * (1 / (n : ℝ) ^ 2) := by ring
            _ ≤ (T : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg T)
        rw [← Finset.mul_sum] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left htele (Nat.cast_nonneg T))
        rwa [mul_one_div] at h2
      have hBpos : 0 < B := by omega
      have hfloor : ((∑ p ∈ P, T / p ^ 2 : ℕ) : ℝ) < ((T / B + 1 : ℕ) : ℝ) := by
        have hdm : T < B * (T / B + 1) := by
          have := Nat.lt_div_mul_add hBpos (a := T)
          linarith [show B * (T / B + 1) = T / B * B + B by ring]
        have hdmR : (T : ℝ) < (B : ℝ) * ((T / B + 1 : ℕ) : ℝ) := by exact_mod_cast hdm
        have hlt : (T : ℝ) / (B : ℝ) < ((T / B + 1 : ℕ) : ℝ) := (div_lt_iff₀ (by positivity)).mpr (by linarith)
        exact lt_of_le_of_lt hreal hlt
      have hnat : ∑ p ∈ P, T / p ^ 2 < T / B + 1 := by exact_mod_cast hfloor
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    -- Wait: hsum_div gave ≤ T / B + 1; actually hnat gave < T / B + 1, i.e., ≤ T / B!
    omega
  calc
    ((Finset.range T).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
        ≤ ((Finset.range (k + 1)).biUnion bad_i).card := Finset.card_le_card hsub_bi
    _ ≤ ∑ i ∈ Finset.range (k + 1), (bad_i i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + Nat.sqrt (M * T) + 1) :=
        Finset.sum_le_sum fun i hi => hcard_i i (by have := Finset.mem_range.mp hi; omega)
    _ = (k + 1) * (T / B + Nat.sqrt (M * T) + 1) := by simp
