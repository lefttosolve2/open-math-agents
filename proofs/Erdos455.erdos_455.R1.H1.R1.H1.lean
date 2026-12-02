import OMAReductions.R_Erdos455_erdos_455_R1_H1_R1

open Filter Finset

open Classical in
theorem OMA.solution : OMA.R_Erdos455_erdos_455_R1_H1_R1.H1 := by
  intro S h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hm0 : 0 < m := by
    have := div_pos (show (4 : ℝ) > 0 by norm_num) hε
    exact_mod_cast this.trans hm
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h m hm0)
  let F := fun T => (Finset.range T).filter (fun v => v ∈ S)
  let C := m * (F (2^K)).card
  have step (k : ℕ) (hk : K ≤ k) : m * (F (2^k)).card ≤ C + 2^k := by
    induction k, hk using Nat.le_induction with
    | base => exact Nat.le_add_right _ _
    | succ k hk ih =>
      let B := (Finset.Ico (2^k) (2^(k+1))).filter (fun v => v ∈ S)
      have hs : F (2^(k+1)) ⊆ F (2^k) ∪ B := by
        intro v hv
        have hv' := Finset.mem_filter.1 hv
        have hvT := Finset.mem_range.1 hv'.1
        by_cases hvL : v < 2^k
        · exact Finset.mem_union.2 (.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 hvL, hv'.2⟩))
        · exact Finset.mem_union.2 (.inr (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.le_of_not_gt hvL, hvT⟩, hv'.2⟩))
      have hsetB : {v : ℕ | v ∈ Set.Ico (2^k) (2^(k+1)) ∧ v ∈ S} = (B : Set ℕ) := by
        ext v
        simp [B]
      have hb := hK k hk
      rw [hsetB, Set.ncard_coe_finset] at hb
      calc
        m * (F (2^(k+1))).card ≤ m * ((F (2^k)).card + B.card) :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
        _ ≤ C + 2^(k+1) := by rw [Nat.mul_add, pow_succ]; omega
  filter_upwards [eventually_ge_atTop (max (2^K) C)] with D hD
  have hDC : C ≤ D := (le_max_right _ _).trans hD
  have hDK : 2^K ≤ D := (le_max_left _ _).trans hD
  have hD0 : D ≠ 0 := (lt_of_lt_of_le (by positivity) hDK).ne'
  let k := Nat.log 2 D
  have hk : K ≤ k := (Nat.le_log_iff_pow_le (by decide) hD0).2 hDK
  have hlo : 2^k ≤ D := Nat.pow_log_le_self 2 hD0
  have hhi : D < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) D
  have hinc : F (D+1) ⊆ F (2^(k+1)) := by
    intro v hv
    obtain ⟨hv, hS⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Finset.mem_range.1 hv).trans_le hhi), hS⟩
  have hct : m * (F (D+1)).card ≤ 3 * D := calc
    _ ≤ m * (F (2^(k+1))).card := Nat.mul_le_mul_left _ (Finset.card_le_card hinc)
    _ ≤ C + 2^(k+1) := step _ (by omega)
    _ ≤ _ := by rw [pow_succ]; omega
  have hset : {v : ℕ | v ≤ D ∧ v ∈ S} = ↑(F (D+1)) := by
    ext v
    simp [F, Nat.lt_succ_iff]
  rw [hset, Set.ncard_coe_finset]
  have hm' : 4 < (m : ℝ) * ε := by
    have := (div_lt_iff₀ hε).1 hm
    simpa [mul_comm] using this
  have hc' : (m : ℝ) * ((F (D+1)).card : ℝ) ≤ 3 * D := by exact_mod_cast hct
  have hmul : (m : ℝ) * ((F (D+1)).card : ℝ) ≤ (m : ℝ) * (ε * D) := by
    calc
      _ ≤ (3 : ℝ) * (D : ℝ) := hc'
      _ ≤ ((m : ℝ) * ε) * D := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := mul_assoc ..
  exact le_of_mul_le_mul_left hmul (by exact_mod_cast hm0)
