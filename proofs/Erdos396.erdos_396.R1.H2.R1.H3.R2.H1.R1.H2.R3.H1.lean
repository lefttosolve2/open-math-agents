import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R3.H1

For `2 * m + 2 ≤ B`, `M = B! ^ (m + 1)` satisfies `i + 1 < M` for all `i ≤ m`, and every prime
`p > B` is coprime to `M`, hence `p ^ 2` is coprime to `M`. Any `t < T` with
`p ^ 2 ∣ (M * (t + 1) - 1) - i = M * (t + 1) - (i + 1)` forces `p ^ 2 ≤ M * T`, so
`p ≤ Nat.sqrt (M * T)`. For each `i ≤ m` and prime `p = B + j + 1 ≤ Nat.sqrt (M * T)`, there are
at most `T / p ^ 2 + 1` solutions `t < T`. Summing via telescoping `1 / (B + j + 1)^2 ≤
1 / (B + j) - 1 / (B + j + 1)` yields `≤ (m + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

namespace OMA.Proof_Erdos396_Up93060_H1

open Finset

private lemma telescope_sum_le (B K : ℕ) (hB : 0 < B) :
    ∑ j ∈ range K, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) ≤ (1 : ℚ) / (B : ℚ) := by
  have hterm : ∀ j ∈ range K,
      ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) ≤
        (1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) := by
    intro j _
    have h1 : (0 : ℚ) < ((B + j : ℕ) : ℚ) := by exact_mod_cast (show 0 < B + j by omega)
    have h2 : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) := by positivity
    have hdiff : ((B + j + 1 : ℕ) : ℚ) - ((B + j : ℕ) : ℚ) = 1 := by push_cast; ring
    have hsub : (1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) =
        1 / (((B + j : ℕ) : ℚ) * ((B + j + 1 : ℕ) : ℚ)) := by
      field_simp
      linarith
    rw [hsub, sq]
    exact one_div_le_one_div_of_le (mul_pos h1 h2)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) h2.le)
  have htele : ∀ n : ℕ,
      ∑ j ∈ range n, ((1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ)) =
        (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + n : ℕ) : ℚ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((B + (n + 1) : ℕ) : ℚ) = ((B + n + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [hcast]
      ring
  calc ∑ j ∈ range K, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2)
      ≤ ∑ j ∈ range K, ((1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ)) :=
        Finset.sum_le_sum hterm
    _ = (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + K : ℕ) : ℚ) := htele K
    _ ≤ (1 : ℚ) / (B : ℚ) := by
        have hnn : (0 : ℚ) ≤ (1 : ℚ) / ((B + K : ℕ) : ℚ) := by positivity
        linarith

private lemma fiber_card_le (T M d p : ℕ) (hd : d < M) (hp : p.Prime) (hM : ¬ p ∣ M) :
    ((range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - d)).card ≤ T / p ^ 2 + 1 := by
  set S := (range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - d)
  by_cases hne : S.Nonempty
  · let t₀ := S.min' hne
    have ht₀S : t₀ ∈ S := S.min'_mem hne
    have ht₀_dvd : p ^ 2 ∣ M * (t₀ + 1) - d := (mem_filter.mp ht₀S).2
    have hcop : Nat.Coprime (p ^ 2) M :=
      ((hp.coprime_iff_not_dvd.mpr hM).pow_left 2)
    have hdvd_diff : ∀ t ∈ S, t₀ ≤ t ∧ p ^ 2 ∣ t - t₀ := by
      intro t ht
      have hle : t₀ ≤ t := S.min'_le t ht
      have ht_dvd : p ^ 2 ∣ M * (t + 1) - d := (mem_filter.mp ht).2
      have h1 : d ≤ M * (t₀ + 1) := by
        have : M ≤ M * (t₀ + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t₀)
        omega
      have h2 : M * (t₀ + 1) ≤ M * (t + 1) := Nat.mul_le_mul_left M (Nat.succ_le_succ hle)
      have hsub_eq : (M * (t + 1) - d) - (M * (t₀ + 1) - d) = M * (t - t₀) := by
        have hmul : M * (t - t₀) + M * (t₀ + 1) = M * (t + 1) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega
      have hdvd_mul : p ^ 2 ∣ M * (t - t₀) := by
        rw [← hsub_eq]
        exact Nat.dvd_sub ht_dvd ht₀_dvd
      exact ⟨hle, hcop.dvd_of_dvd_mul_left hdvd_mul⟩
    have hinj : Set.InjOn (fun t => (t - t₀) / p ^ 2) (S : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      obtain ⟨hle1, hd1⟩ := hdvd_diff t₁ ht₁
      obtain ⟨hle2, hd2⟩ := hdvd_diff t₂ ht₂
      have hdiff : t₁ - t₀ = t₂ - t₀ := by
        calc t₁ - t₀ = p ^ 2 * ((t₁ - t₀) / p ^ 2) := (Nat.mul_div_cancel' hd1).symm
          _ = p ^ 2 * ((t₂ - t₀) / p ^ 2) := by rw [heq]
          _ = t₂ - t₀ := Nat.mul_div_cancel' hd2
      omega
    have himg : S.image (fun t => (t - t₀) / p ^ 2) ⊆ range (T / p ^ 2 + 1) := by
      intro q hq
      rcases mem_image.mp hq with ⟨t, htS, rfl⟩
      have htT : t < T := mem_range.mp (mem_filter.mp htS).1
      have hle : (t - t₀) / p ^ 2 ≤ T / p ^ 2 :=
        Nat.div_le_div_right (by omega : t - t₀ ≤ T)
      exact mem_range.mpr (by omega)
    calc S.card = (S.image (fun t => (t - t₀) / p ^ 2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (range (T / p ^ 2 + 1)).card := Finset.card_le_card himg
      _ = T / p ^ 2 + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3.H1 := by
  classical
  intro m B T hB
  dsimp only
  set M := B.factorial ^ (m + 1)
  have hB_pos : 0 < B := by omega
  have hBM : B ≤ M :=
    (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega : m + 1 ≠ 0) _)
  have hM_not_dvd : ∀ p : ℕ, p.Prime → B < p → ¬ p ∣ M := by
    intro p hp hBp hdvd
    have hfac : p ∣ B.factorial := hp.dvd_of_dvd_pow hdvd
    have hle : p ≤ B := (hp.dvd_factorial).mp hfac
    omega
  set K := Nat.sqrt (M * T) - B
  set P := (range K).filter (fun j => (B + j + 1).Prime)
  let bad := (Icc 1 (m + 1)).biUnion (fun d =>
    P.biUnion (fun j => (range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d)))
  have hsub : (range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆ bad := by
    intro t ht
    rcases mem_filter.mp ht with ⟨htT, p, hp, hBp, i, him, hdvd⟩
    have htT' : t < T := mem_range.mp htT
    have hdvd' : p ^ 2 ∣ M * (t + 1) - (i + 1) := by
      rwa [Nat.sub_sub, Nat.add_comm 1 i] at hdvd
    have hd_lt_M : i + 1 < M := by omega
    have hpos : 0 < M * (t + 1) - (i + 1) := by
      have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      omega
    have hleMT : M * (t + 1) - (i + 1) ≤ M * T := by
      have : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
      omega
    have hp2_le : p ^ 2 ≤ M * T := (Nat.le_of_dvd hpos hdvd').trans hleMT
    have hp_sqrt : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by simpa only [sq] using hp2_le)
    let j := p - B - 1
    have hBj : B + j + 1 = p := by omega
    have hjP : j ∈ P := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rwa [hBj]
    refine mem_biUnion.mpr ⟨i + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    refine mem_biUnion.mpr ⟨j, hjP, mem_filter.mpr ⟨htT, ?_⟩⟩
    rwa [hBj]
  have hsum_div : ∑ j ∈ P, T / (B + j + 1) ^ 2 ≤ T / B := by
    have hQ : ((∑ j ∈ P, T / (B + j + 1) ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
      calc ((∑ j ∈ P, T / (B + j + 1) ^ 2 : ℕ) : ℚ)
          = ∑ j ∈ P, ((T / (B + j + 1) ^ 2 : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ∑ j ∈ P, (T : ℚ) * ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hp2 : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) ^ 2 := by positivity
            rw [mul_one_div, le_div_iff₀ hp2]
            have hnat : (T / (B + j + 1) ^ 2) * (B + j + 1) ^ 2 ≤ T :=
              Nat.div_mul_le_self T ((B + j + 1) ^ 2)
            exact_mod_cast hnat
        _ ≤ ∑ j ∈ range K, (T : ℚ) * ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = (T : ℚ) * ∑ j ∈ range K, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (T : ℚ) * ((1 : ℚ) / (B : ℚ)) :=
            mul_le_mul_of_nonneg_left (telescope_sum_le B K hB_pos) (Nat.cast_nonneg T)
        _ = (T : ℚ) / (B : ℚ) := by ring
    have hB_rpos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB_pos
    have hmulQ : ((∑ j ∈ P, T / (B + j + 1) ^ 2 : ℕ) : ℚ) * (B : ℚ) ≤ (T : ℚ) :=
      (le_div_iff₀ hB_rpos).mp hQ
    have hmulN : (∑ j ∈ P, T / (B + j + 1) ^ 2) * B ≤ T := by exact_mod_cast hmulQ
    exact (Nat.le_div_iff_mul_le hB_pos).mpr hmulN
  have hP_le : P.card ≤ Nat.sqrt (M * T) + 1 := by
    have h1 : P.card ≤ K := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [card_range])
    omega
  have hinner : ∀ d ∈ Icc 1 (m + 1),
      (P.biUnion (fun j => (range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d))).card ≤
        T / B + Nat.sqrt (M * T) + 1 := by
    intro d hd
    have hd_le : d ≤ m + 1 := (mem_Icc.mp hd).2
    calc (P.biUnion (fun j => (range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d))).card
        ≤ ∑ j ∈ P, ((range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ P, (T / (B + j + 1) ^ 2 + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hp : (B + j + 1).Prime := (mem_filter.mp hj).2
          exact fiber_card_le T M d (B + j + 1) (by omega) hp (hM_not_dvd _ hp (by omega))
      _ = (∑ j ∈ P, T / (B + j + 1) ^ 2) + P.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ T / B + (Nat.sqrt (M * T) + 1) := Nat.add_le_add hsum_div hP_le
      _ = T / B + Nat.sqrt (M * T) + 1 := by omega
  calc ((range T).filter (fun t =>
          ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
      ≤ bad.card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Icc 1 (m + 1),
          (P.biUnion (fun j => (range T).filter (fun t => (B + j + 1) ^ 2 ∣ M * (t + 1) - d))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Icc 1 (m + 1), (T / B + Nat.sqrt (M * T) + 1) := Finset.sum_le_sum hinner
    _ = (m + 1) * (T / B + Nat.sqrt (M * T) + 1) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        simp

end OMA.Proof_Erdos396_Up93060_H1

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3.H1 :=
  OMA.Proof_Erdos396_Up93060_H1.solution_aux
