import OMAReductions.R_oeis_a335925_R1

-- Step oeis-a335925.R1.H1: hypothesis H1 of reduction oeis-a335925.R1
-- Credit: @LK46DPA
-- H1 := ∀ n : ℕ, 1 ≤ n → (A000522 (n - 1)) ∈ {k : ℕ | 1 ≤ k ∧ a k = n}

namespace OeisA335925R1H1Proof

open OMA.S_oeis_a335925

private lemma A000522_zero : A000522 0 = 1 := by decide

private lemma A000522_succ (n : ℕ) : A000522 (n + 1) = (n + 1) * A000522 n + 1 := by
  unfold A000522
  rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos (n + 1))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega))]

lemma A000522_pos (n : ℕ) : 1 ≤ A000522 n := by
  induction n with
  | zero => decide
  | succ n _ => rw [A000522_succ]; omega

private lemma a_succ_of_pos {k : ℕ} (hk : 1 ≤ k) : a (k + 1) = a (k / a k) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [a.eq_3]

private lemma ineq1 (m s : ℕ) (hm : 2 ≤ m) (hs : 1 ≤ s) : m + 1 ≤ m * (m * s + 1) - 1 := by
  have hms : 1 ≤ m * s := Nat.mul_pos (by omega) hs
  have h1 : 1 ≤ m * (m * s + 1) := Nat.mul_pos (by omega) (by omega)
  zify [h1]
  nlinarith

private lemma ineq2 (m s : ℕ) (hm : 2 ≤ m) (hs : 1 ≤ s) :
    (m - 1) * s * (m + 1) ≤ m * (m * s + 1) - 1 := by
  have hms : 1 ≤ m * s := Nat.mul_pos (by omega) hs
  have h1 : 1 ≤ m * (m * s + 1) := Nat.mul_pos (by omega) (by omega)
  zify [show 1 ≤ m by omega, h1]
  nlinarith

private lemma ineq3 (m s x : ℕ) (hm : 2 ≤ m) (hmx : m ≤ x) :
    m * (m * s + 1) - 1 ≤ x * (m * s) + (x - 1) := by
  have h1 : 1 ≤ m * (m * s + 1) := Nat.mul_pos (by omega) (by omega)
  zify [h1, show 1 ≤ x by omega]
  nlinarith

private lemma a_invariant (n : ℕ) (hn : 1 ≤ n) :
    (∀ k, 1 ≤ k → k < A000522 n → a k ≤ n) ∧
    (∀ k, 1 ≤ k → (n - 1) * A000522 (n - 1) ≤ k → k ≤ n * A000522 (n - 1) → a k = n) ∧
    (∀ k, A000522 (n - 1) ≤ k → k < A000522 n → n - 1 ≤ a k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ha1 : a 1 = 1 := by simp [a]
    have ha2 : a 2 = 2 := by rw [a_succ_of_pos (by omega : 1 ≤ 1), ha1]; simp [ha1]
    have ha3 : a 3 = 2 := by rw [a_succ_of_pos (by omega : 1 ≤ 2), ha2]; simp [ha1]
    have ha4 : a 4 = 2 := by rw [a_succ_of_pos (by omega : 1 ≤ 3), ha3]; simp [ha1]
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · refine ⟨?_, ?_, ?_⟩
      · intro k hk1 hk2
        have : k = 1 := by simp [A000522_succ, A000522_zero] at hk2; omega
        subst this; omega
      · intro k hk1 _ hk2
        have : k = 1 := by simp [A000522_zero] at hk2; omega
        subst this; omega
      · intro k _ _; omega
    · refine ⟨?_, ?_, ?_⟩
      · intro k hk1 hk5
        have hS2 : A000522 2 = 5 := by decide
        rw [hS2] at hk5
        interval_cases k <;> omega
      · intro k hk1 hlo hhi
        have hS1 : A000522 1 = 2 := by decide
        rw [hS1] at hlo hhi
        interval_cases k <;> omega
      · intro k hlo hhi
        have hS1 : A000522 1 = 2 := by decide
        have hS2 : A000522 2 = 5 := by decide
        rw [hS1] at hlo; rw [hS2] at hhi
        interval_cases k <;> omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm2 : 2 ≤ m := by omega
      obtain ⟨hP1, hP2, hP3⟩ := ih m (by omega) (by omega)
      obtain ⟨hP1', hP2', _⟩ := ih (m - 1) (by omega) (by omega)
      have hS_eq : A000522 m = m * A000522 (m - 1) + 1 := by
        have hm' : (m - 1) + 1 = m := by omega
        calc A000522 m = A000522 ((m - 1) + 1) := by rw [hm']
          _ = ((m - 1) + 1) * A000522 (m - 1) + 1 := A000522_succ (m - 1)
          _ = m * A000522 (m - 1) + 1 := by rw [hm']
      have hSm_pos : 1 ≤ A000522 m := A000522_pos m
      have hSm1_pos : 1 ≤ A000522 (m - 1) := A000522_pos (m - 1)
      have hSm2_pos : 1 ≤ A000522 (m - 2) := A000522_pos (m - 2)
      have hSm_minus : A000522 (m - 1) = (m - 1) * A000522 (m - 2) + 1 := by
        have hm' : (m - 2) + 1 = m - 1 := by omega
        calc A000522 (m - 1) = A000522 ((m - 2) + 1) := by rw [hm']
          _ = ((m - 2) + 1) * A000522 (m - 2) + 1 := A000522_succ (m - 2)
          _ = (m - 1) * A000522 (m - 2) + 1 := by rw [hm']
      have h_le_mS : ∀ k, 1 ≤ k → k ≤ m * A000522 m →
          a k ≤ m + 1 ∧ (A000522 m ≤ k → m ≤ a k) := by
        intro k hk1 hk_hi
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          by_cases hk_lt : k < A000522 m
          · exact ⟨(hP1 k hk1 hk_lt).trans (by omega), fun hge => by omega⟩
          · have hk_ge : A000522 m ≤ k := by omega
            have hkm1_ge1 : 1 ≤ k - 1 := by
              have : 2 ≤ A000522 m := by nlinarith [hS_eq, hSm1_pos, hm2]
              omega
            have hkm1_lt : k - 1 < k := by omega
            have hprev_lo : m ≤ a (k - 1) := by
              by_cases hkm1_ltS : k - 1 < A000522 m
              · have : k - 1 = m * A000522 (m - 1) := by omega
                rw [this]
                exact (hP2 (m * A000522 (m - 1)) (by nlinarith)
                  (Nat.mul_le_mul_right _ (by omega)) le_rfl).ge
              · exact (ihk (k - 1) hkm1_lt hkm1_ge1 (by omega)).2 (by omega)
            have hprev_hi : a (k - 1) ≤ m + 1 := by
              by_cases hkm1_ltS : k - 1 < A000522 m
              · exact (hP1 (k - 1) hkm1_ge1 hkm1_ltS).trans (by omega)
              · exact (ihk (k - 1) hkm1_lt hkm1_ge1 (by omega)).1
            have ha_eq : a k = a ((k - 1) / a (k - 1)) + 1 := by
              have h1 := a_succ_of_pos hkm1_ge1
              rwa [Nat.sub_add_cancel hk1] at h1
            let q := (k - 1) / a (k - 1)
            have hq_pos : 1 ≤ q := by
              dsimp [q]
              rw [Nat.le_div_iff_mul_le (by omega), one_mul]
              have h2S : 2 ≤ A000522 (m - 1) := by
                zify [show 1 ≤ m by omega] at hSm_minus ⊢
                nlinarith [hSm2_pos, hm2]
              have : m + 1 ≤ m * A000522 (m - 1) := by nlinarith
              omega
            have hq_lo_bound : (m - 2) * A000522 (m - 2) ≤ q := by
              dsimp [q]
              rw [Nat.le_div_iff_mul_le (by omega)]
              calc (m - 2) * A000522 (m - 2) * a (k - 1)
                  ≤ (m - 2) * A000522 (m - 2) * (m + 1) := Nat.mul_le_mul_left _ hprev_hi
                _ ≤ m * ((m - 1) * A000522 (m - 2) + 1) := by
                  zify [show 1 ≤ m by omega, hm2]
                  nlinarith [hSm2_pos]
                _ = m * A000522 (m - 1) := by rw [← hSm_minus]
                _ ≤ k - 1 := by omega
            have haq_lo : m - 1 ≤ a q := by
              by_cases hq_lt1 : q < A000522 (m - 1)
              · have hq_le1 : q ≤ (m - 1) * A000522 (m - 2) := by omega
                exact (hP2' q hq_pos hq_lo_bound hq_le1).ge
              · by_cases hq_lt2 : q < A000522 m
                · exact hP3 q (by omega) hq_lt2
                · have hq_lt_k : q < k := by
                    dsimp [q]
                    exact (Nat.div_lt_self (by omega) (by omega)).trans_le (Nat.sub_le k 1)
                  have := (ihk q hq_lt_k hq_pos (by omega)).2 (by omega)
                  omega
            have hq_hi_bound : q < A000522 m := by
              dsimp [q]
              rw [Nat.div_lt_iff_lt_mul (by omega)]
              by_cases ha_m1 : a (k - 1) = m + 1
              · rw [ha_m1]
                calc k - 1 < m * A000522 m := by omega
                  _ ≤ A000522 m * (m + 1) := by nlinarith
              · have ha_m : a (k - 1) = m := by omega
                rw [ha_m]
                calc k - 1 < m * A000522 m := by omega
                  _ = A000522 m * m := mul_comm _ _
            have haq_hi : a q ≤ m := hP1 q hq_pos hq_hi_bound
            change m - 1 ≤ a ((k - 1) / a (k - 1)) at haq_lo
            change a ((k - 1) / a (k - 1)) ≤ m at haq_hi
            rw [ha_eq]
            exact ⟨by omega, fun _ => by omega⟩
      have h_interval : ∀ k, 1 ≤ k → m * A000522 m ≤ k → k ≤ (m + 1) * A000522 m → a k = m + 1 := by
        intro k hk1 hlo hhi
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          have hkm1_ge1 : 1 ≤ k - 1 := by
            have : 2 ≤ m * A000522 m := by nlinarith
            omega
          have hprev_lo : m ≤ a (k - 1) := by
            by_cases hk_eq : k = m * A000522 m
            · have hgeS : A000522 m ≤ k - 1 := by
                zify [hk1]
                have hkz : (k : ℤ) = (m : ℤ) * A000522 m := by exact_mod_cast hk_eq
                nlinarith [hSm_pos, hm2]
              exact (h_le_mS (k - 1) hkm1_ge1 (by omega)).2 hgeS
            · have := ihk (k - 1) (by omega) hkm1_ge1 (by omega) (by omega)
              omega
          have hprev_hi : a (k - 1) ≤ m + 1 := by
            by_cases hk_eq : k = m * A000522 m
            · exact (h_le_mS (k - 1) hkm1_ge1 (by omega)).1
            · have := ihk (k - 1) (by omega) hkm1_ge1 (by omega) (by omega)
              omega
          have ha_eq : a k = a ((k - 1) / a (k - 1)) + 1 := by
            have h1 := a_succ_of_pos hkm1_ge1
            rwa [Nat.sub_add_cancel hk1] at h1
          let q := (k - 1) / a (k - 1)
          have hq_pos : 1 ≤ q := by
            dsimp [q]
            rw [Nat.le_div_iff_mul_le (by omega), one_mul]
            calc a (k - 1) ≤ m + 1 := hprev_hi
              _ ≤ m * (m * A000522 (m - 1) + 1) - 1 := ineq1 m (A000522 (m - 1)) hm2 hSm1_pos
              _ = m * A000522 m - 1 := by rw [← hS_eq]
              _ ≤ k - 1 := by omega
          have hq_lo : (m - 1) * A000522 (m - 1) ≤ q := by
            dsimp [q]
            rw [Nat.le_div_iff_mul_le (by omega)]
            calc (m - 1) * A000522 (m - 1) * a (k - 1)
                ≤ (m - 1) * A000522 (m - 1) * (m + 1) := Nat.mul_le_mul_left _ hprev_hi
              _ ≤ m * (m * A000522 (m - 1) + 1) - 1 := ineq2 m (A000522 (m - 1)) hm2 hSm1_pos
              _ = m * A000522 m - 1 := by rw [← hS_eq]
              _ ≤ k - 1 := by omega
          have hq_hi : q ≤ m * A000522 (m - 1) := by
            dsimp [q]
            rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
            by_cases hk_eq : k = m * A000522 m
            · have h1 := ineq3 m (A000522 (m - 1)) (a (k - 1)) hm2 hprev_lo
              rw [← hS_eq] at h1
              omega
            · have hprev_eq : a (k - 1) = m + 1 :=
                ihk (k - 1) (by omega) hkm1_ge1 (by omega) (by omega)
              rw [hprev_eq]
              calc k - 1 ≤ (m + 1) * A000522 m - 1 := by omega
                _ = (m + 1) * (m * A000522 (m - 1) + 1) - 1 := by rw [hS_eq]
                _ = (m + 1) * (m * A000522 (m - 1)) + (m + 1 - 1) := by ring_nf; omega
          have haq : a q = m := hP2 q hq_pos hq_lo hq_hi
          rw [ha_eq, haq]
      refine ⟨?_, h_interval, ?_⟩
      · intro k hk1 hk_lt
        rw [A000522_succ] at hk_lt
        by_cases hk_le : k ≤ m * A000522 m
        · exact (h_le_mS k hk1 hk_le).1
        · exact (h_interval k hk1 (by omega) (by omega)).le
      · intro k hk_lo hk_lt
        have hk1 : 1 ≤ k := hSm_pos.trans hk_lo
        rw [A000522_succ] at hk_lt
        by_cases hk_le : k ≤ m * A000522 m
        · exact (h_le_mS k hk1 hk_le).2 hk_lo
        · have := h_interval k hk1 (by omega) (by omega)
          omega

lemma a_A000522 (n : ℕ) (hn : 1 ≤ n) : a (A000522 (n - 1)) = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm1
    · rw [show (0 + 1 - 1 : ℕ) = 0 by rfl, A000522_zero]; simp [a]
    · have hS : A000522 m = m * A000522 (m - 1) + 1 := by
        have hm' : (m - 1) + 1 = m := by omega
        calc A000522 m = A000522 ((m - 1) + 1) := by rw [hm']
          _ = ((m - 1) + 1) * A000522 (m - 1) + 1 := A000522_succ (m - 1)
          _ = m * A000522 (m - 1) + 1 := by rw [hm']
      have hpos : 1 ≤ m * A000522 (m - 1) := by nlinarith [A000522_pos (m - 1)]
      have hprev : a (m * A000522 (m - 1)) = m :=
        (a_invariant m hm1).2.1 _ hpos (Nat.mul_le_mul_right _ (by omega)) le_rfl
      rw [show m + 1 - 1 = m by omega, hS, a_succ_of_pos hpos, hprev,
        Nat.mul_div_cancel_left _ hm1, ih hm1]

end OeisA335925R1H1Proof

theorem OMA.solution : OMA.R_oeis_a335925_R1.H1 := by
  intro n hn
  exact ⟨OeisA335925R1H1Proof.A000522_pos (n - 1), OeisA335925R1H1Proof.a_A000522 n hn⟩
