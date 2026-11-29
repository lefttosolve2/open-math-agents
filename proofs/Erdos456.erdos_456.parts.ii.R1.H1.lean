import OMAReductions.R_Erdos456_erdos_456_parts_ii_R1

namespace Erdos456Bridge

open Filter Topology

lemma m_pos {n : ℕ} (hn : n ≠ 0) : 0 < Erdos456.m n := by
  obtain ⟨q, hq, -, hq1⟩ := Nat.exists_prime_gt_modEq_one 0 hn
  have hmem : q ∈ {k | 0 < k ∧ n ∣ Nat.totient k} := by
    refine ⟨hq.pos, ?_⟩
    rw [Nat.totient_prime hq]
    exact (Nat.modEq_iff_dvd' hq.one_le).mp hq1.symm
  unfold Erdos456.m
  exact (Nat.sInf_mem ⟨q, hmem⟩).1

lemma count_split (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    Nat.count P N + Nat.count (fun n => ¬ P n) N = N := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
    Finset.card_filter_add_card_filter_not, Finset.card_range]

lemma count_le_of_imp (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (N : ℕ)
    (h : ∀ n < N, P n → Q n) : Nat.count P N ≤ Nat.count Q N := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨hn.1, h n hn.1 hn.2⟩

end Erdos456Bridge

open Filter Topology in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R1.H1 := by
  intro h
  have h' : ∀ K : ℕ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      K * Nat.count (fun n => Erdos456.p n < K * Erdos456.m n) N ≤ N := by
    intro K
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact ⟨0, fun N _ => by simp⟩
    · exact h K K hK hK
  choose N0 hN0 using h'
  let T : ℕ → ℕ := fun K => (∑ j ∈ Finset.range (K + 1), N0 j) + K
  have hTN0 : ∀ K, N0 K ≤ T K := fun K =>
    le_trans (Finset.single_le_sum (f := N0) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ K)) (Nat.le_add_right _ _)
  have hTK : ∀ K, K ≤ T K := fun K => Nat.le_add_left _ _
  let blk : ℕ → ℕ := fun n => Nat.findGreatest (fun k => T k ≤ n) n
  have b1 : ∀ K n, T K ≤ n → K ≤ blk n := fun K n hK =>
    Nat.le_findGreatest (le_trans (hTK K) hK) hK
  have b2 : ∀ n, blk n ≠ 0 → T (blk n) ≤ n := fun n hne =>
    Nat.findGreatest_of_ne_zero (P := fun k => T k ≤ n) (n := n) rfl hne
  have b3 : ∀ m n, m ≤ n → blk m ≤ blk n := fun m n hmn =>
    Nat.findGreatest_mono (fun k hk => le_trans hk hmn) hmn
  obtain ⟨A, hAdef⟩ : ∃ A : Set ℕ, A = {n | blk n * Erdos456.m n ≤ Erdos456.p n} := ⟨_, rfl⟩
  refine ⟨A, ?_, ?_⟩
  · have hblk : Tendsto blk atTop atTop :=
      tendsto_atTop.2 fun K => eventually_atTop.2 ⟨T K, fun n hn => b1 K n hn⟩
    have hlow : Tendsto (fun N => (1 : ℝ) - ((blk N : ℝ))⁻¹) atTop (𝓝 1) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hblk)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (T 1)] with N hN
      have hK1 : 1 ≤ blk N := b1 1 N hN
      have hNpos : 1 ≤ N := le_trans (hTK 1) hN
      have hc : Nat.count (fun n => n ∉ A) N ≤
          Nat.count (fun n => Erdos456.p n < blk N * Erdos456.m n) N := by
        apply Erdos456Bridge.count_le_of_imp
        intro n hn hnA
        have hlt : Erdos456.p n < blk n * Erdos456.m n := by
          rw [hAdef] at hnA
          exact lt_of_not_ge hnA
        exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ (b3 n N hn.le))
      have hbound := hN0 (blk N) N (le_trans (hTN0 _) (b2 N (by omega)))
      have hsplit := Erdos456Bridge.count_split (fun n => n ∈ A) N
      have key : blk N * Nat.count (fun n => n ∉ A) N ≤ N :=
        le_trans (Nat.mul_le_mul_left _ hc) hbound
      have hKr : (1 : ℝ) ≤ (blk N : ℝ) := by exact_mod_cast hK1
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hsplitr : (Nat.count (fun n => n ∈ A) N : ℝ) +
          (Nat.count (fun n => n ∉ A) N : ℝ) = (N : ℝ) := by exact_mod_cast hsplit
      have keyr : (blk N : ℝ) * (Nat.count (fun n => n ∉ A) N : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast key
      rw [le_div_iff₀ hNr, sub_mul, one_mul]
      have hinv : ((blk N : ℝ))⁻¹ * (N : ℝ) ≥ (Nat.count (fun n => n ∉ A) N : ℝ) := by
        rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hsplit := Erdos456Bridge.count_split (fun n => n ∈ A) N
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_one hNr]
      exact_mod_cast (show Nat.count (fun n => n ∈ A) N ≤ N by omega)
  · rw [tendsto_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_ge b
    filter_upwards [Filter.mem_inf_of_left (eventually_ge_atTop (max (T K) 1)),
      Filter.mem_inf_of_right (mem_principal_self A)] with n hn hnA
    have hKn : K ≤ blk n := b1 K n (le_trans (le_max_left _ _) hn)
    have hmpos : 0 < Erdos456.m n :=
      Erdos456Bridge.m_pos (by have := le_trans (le_max_right _ _) hn; omega)
    have hA : blk n * Erdos456.m n ≤ Erdos456.p n := by
      rw [hAdef] at hnA
      exact hnA
    have hmr : (0 : ℝ) < (Erdos456.m n : ℝ) := by exact_mod_cast hmpos
    have h2 : ((K * Erdos456.m n : ℕ) : ℝ) ≤ (Erdos456.p n : ℝ) := by
      exact_mod_cast le_trans (Nat.mul_le_mul_right _ hKn) hA
    rw [le_div_iff₀ hmr]
    push_cast at h2
    nlinarith
