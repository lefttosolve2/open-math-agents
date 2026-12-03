import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R3.H1

open scoped Classical

namespace E396Sq

lemma tele (T B : ℕ) (hB : 1 ≤ B) :
    ∀ d, (∑ n ∈ Finset.Ioc B (B + d), T / n ^ 2) + T / (B + d) ≤ T / B := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show B + (d + 1) = (B + d) + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    have key : T / ((B + d + 1) ^ 2) + T / (B + d + 1) ≤ T / (B + d) := by
      set N := B + d
      have hN : 1 ≤ N := by omega
      have h1 : T / ((N + 1) ^ 2) ≤ T / (N + 1) / N := by
        rw [Nat.div_div_eq_div_mul]
        apply Nat.div_le_div_left _ (by positivity)
        nlinarith
      have h2 : T / (N + 1) / N + T / (N + 1) ≤ T / N := by
        set u := T / (N + 1)
        have hu : u * (N + 1) ≤ T := Nat.div_mul_le_self T (N + 1)
        have : u / N + u = (u + N * u) / N := by
          rw [Nat.add_mul_div_left _ _ (by omega)]
        rw [this]
        apply Nat.div_le_div_right
        nlinarith
      omega
    omega

lemma count_one (M q c T : ℕ) (_hq : 0 < q) (hcop : Nat.Coprime q M) (hc : c ≤ M) :
    ((Finset.range T).filter (fun t => q ∣ M * (t + 1) - c)).card ≤ T / q + 1 := by
  have : ((Finset.range T).filter (fun t => q ∣ M * (t + 1) - c)).card ≤
      (Finset.range (T / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun t => t / q)
    · intro t ht
      have ht' := ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht' ⊢
      have := Nat.div_le_div_right (c := q) (show t ≤ T by omega)
      omega
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht1 ht2 heq
      have hc1 : c ≤ M * (t1 + 1) := le_trans hc (Nat.le_mul_of_pos_right _ (by omega))
      have hc2 : c ≤ M * (t2 + 1) := le_trans hc (Nat.le_mul_of_pos_right _ (by omega))
      have e1 := (Nat.modEq_iff_dvd' hc1).mpr ht1.2
      have e2 := (Nat.modEq_iff_dvd' hc2).mpr ht2.2
      have e3 : M * (t1 + 1) ≡ M * (t2 + 1) [MOD q] := e1.symm.trans e2
      have e4 : t1 + 1 ≡ t2 + 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop e3
      have e5 : t1 ≡ t2 [MOD q] := Nat.ModEq.add_right_cancel' 1 e4
      unfold Nat.ModEq at e5
      have d1 := Nat.div_add_mod t1 q
      have d2 := Nat.div_add_mod t2 q
      rw [← d1, ← d2, heq, e5]
  simpa using this

end E396Sq

open E396Sq in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3.H1 := by
  intro m B T hB M
  have hMB : B ≤ M := (Nat.self_le_factorial B).trans (Nat.le_self_pow (by omega) _)
  set S := Nat.sqrt (M * T) with hS
  have hi : ∀ i ≤ m, ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤ T / B + S + 1 := by
    intro i hi
    calc _ ≤ (((Finset.Ioc B S).filter Nat.Prime).biUnion (fun p =>
            (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - (1 + i)))).card := by
          apply Finset.card_le_card
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_range] at ht
          obtain ⟨htT, p, hp, hBp, hdvd⟩ := ht
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
          refine ⟨p, ⟨⟨hBp, ?_⟩, hp⟩, htT, ?_⟩
          · rw [hS, Nat.le_sqrt]
            have hM1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
            have hpos : 0 < M * (t + 1) - 1 - i := by omega
            have h1 := Nat.le_of_dvd hpos hdvd
            have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left _ htT
            have h3 : p * p = p ^ 2 := by ring
            omega
          · rwa [Nat.sub_sub] at hdvd
      _ ≤ ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime,
            ((Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - (1 + i))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (T / p ^ 2 + 1) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          apply count_one
          · have := hp.2.pos
            positivity
          · have hc : Nat.Coprime p B.factorial :=
              (Nat.Prime.coprime_iff_not_dvd hp.2).mpr
                (fun h => by have := (Nat.Prime.dvd_factorial hp.2).mp h; omega)
            exact Nat.Coprime.pow 2 (m + 1) hc
          · omega
      _ ≤ ∑ p ∈ Finset.Ioc B S, (T / p ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ p ∈ Finset.Ioc B S, T / p ^ 2 + (S - B) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ T / B + S + 1 := by
          have h1 := tele T B (by omega) (S - B)
          have h2 : ∑ p ∈ Finset.Ioc B S, T / p ^ 2 ≤ ∑ p ∈ Finset.Ioc B (B + (S - B)), T / p ^ 2 :=
            Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc_right (by omega))
          have h3 := Nat.zero_le (T / (B + (S - B)))
          omega
  calc _ ≤ ((Finset.range (m + 1)).biUnion (fun i => (Finset.range T).filter (fun t =>
          ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i))).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion] at ht ⊢
        obtain ⟨htT, p, hp, hBp, i, him, hdvd⟩ := ht
        exact ⟨i, by omega, htT, p, hp, hBp, hdvd⟩
    _ ≤ ∑ i ∈ Finset.range (m + 1), ((Finset.range T).filter (fun t =>
          ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (m + 1), (T / B + S + 1) :=
        Finset.sum_le_sum (fun i hi' => hi i (by simp at hi'; omega))
    _ = (m + 1) * (T / B + S + 1) := by simp
