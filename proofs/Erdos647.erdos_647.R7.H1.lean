import OMAReductions.R_Erdos647_erdos_647_R7

-- Proof of Erdos647.erdos_647.R7.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos647.erdos_647.R7.H1`

Proves:
1. For every `m : ℕ`, `σ 0 m ≤ 2 * Nat.sqrt m` (via paired divisors `d` and `m / d`).
2. For every `n > 24`, if `⨆ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2`, then `4 ∣ n` (via explicit
   4-element and 5-element divisor lower bounds on `n - 1` and `n - 2`).
3. For every `n > 24`, the global supremum bound `⨆ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2` is
   equivalent to `4 ∣ n ∧ ∀ k, 1 ≤ k → k < 2 * Nat.sqrt n → σ 0 (n - k) ≤ k + 2`.
-/

namespace OMA.P_Erdos647_erdos_647_R7_H1

open ArithmeticFunction.sigma Finset

lemma sigma_zero_eq_card_divisors (m : ℕ) : σ 0 m = m.divisors.card := by
  simp [ArithmeticFunction.sigma_apply]

lemma sigma_zero_le_two_mul_sqrt (m : ℕ) : σ 0 m ≤ 2 * Nat.sqrt m := by
  rw [sigma_zero_eq_card_divisors]
  by_cases hm0 : m = 0
  · subst hm0; simp
  let S : Finset ℕ := Finset.Icc 1 (Nat.sqrt m)
  have hsub : m.divisors ⊆ S ∪ S.image (fun d => m / d) := by
    intro d hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases hle : d ≤ Nat.sqrt m
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m / d, ?_, Nat.div_div_self hd_dvd hm0⟩)
      have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_dvd) hd_pos
      have hq_le : m / d ≤ Nat.sqrt m := by
        by_contra hq_gt
        have h1 : Nat.sqrt m + 1 ≤ d := by omega
        have h2 : Nat.sqrt m + 1 ≤ m / d := by omega
        have hmul : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ d * (m / d) :=
          Nat.mul_le_mul h1 h2
        rw [Nat.mul_div_cancel' hd_dvd] at hmul
        have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
        omega
      exact Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩
  calc m.divisors.card
      ≤ (S ∪ S.image (fun d => m / d)).card := Finset.card_le_card hsub
    _ ≤ S.card + (S.image (fun d => m / d)).card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Nat.sqrt m := by simp [S, Nat.card_Icc]; omega

lemma four_dvd_of_bound {n : ℕ} (hn24 : 24 < n)
    (h : ∀ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2) : 4 ∣ n := by
  have h1 : σ 0 (n - 1) ≤ 3 := by
    have := h ⟨n - 1, by omega⟩
    dsimp only at this
    omega
  have h2 : σ 0 (n - 2) ≤ 4 := by
    have := h ⟨n - 2, by omega⟩
    dsimp only at this
    omega
  -- First show 2 ∣ n
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have h2_pred : 2 ∣ (n - 1) := by omega
    obtain ⟨a, ha⟩ := h2_pred
    have ha12 : 12 ≤ a := by omega
    let T : Finset ℕ := {1, 2, a, 2 * a}
    have hT_sub : T ⊆ (n - 1).divisors := by
      intro d hd
      rw [ha, Nat.mem_divisors]
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | hd | hd
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨dvd_mul_right 2 a, by omega⟩
      · rw [hd]; exact ⟨dvd_mul_left a 2, by omega⟩
      · rw [hd]; exact ⟨dvd_rfl, by omega⟩
    have hT_card : T.card = 4 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_singleton]
    have hge4 : 4 ≤ σ 0 (n - 1) := by
      rw [sigma_zero_eq_card_divisors, ← hT_card]
      exact Finset.card_le_card hT_sub
    omega
  -- Now show 4 ∣ n
  by_contra h4not
  have h4_pred2 : 4 ∣ (n - 2) := by omega
  obtain ⟨c, hc⟩ := h4_pred2
  have hc5 : 5 ≤ c := by omega
  let U : Finset ℕ := {1, 2, 4, 2 * c, 4 * c}
  have hU_sub : U ⊆ (n - 2).divisors := by
    intro d hd
    rw [hc, Nat.mem_divisors]
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨⟨2 * c, by ring⟩, by omega⟩
    · exact ⟨dvd_mul_right 4 c, by omega⟩
    · exact ⟨⟨2, by ring⟩, by omega⟩
    · exact ⟨dvd_rfl, by omega⟩
  have hU_card : U.card = 5 := by
    dsimp only [U]
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
  have hge5 : 5 ≤ σ 0 (n - 2) := by
    rw [sigma_zero_eq_card_divisors, ← hU_card]
    exact Finset.card_le_card hU_sub
  omega

lemma two_sqrt_lt_self {n : ℕ} (hn24 : 24 < n) : 2 * Nat.sqrt n < n := by
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hge5 : 5 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  nlinarith

end OMA.P_Erdos647_erdos_647_R7_H1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R7.H1 := by
  refine ⟨OMA.P_Erdos647_erdos_647_R7_H1.sigma_zero_le_two_mul_sqrt, ?_⟩
  intro n hn24
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hsup
    have hall : ∀ m : Fin n, (m : ℕ) + ArithmeticFunction.sigma 0 m ≤ n + 2 :=
      fun m => (le_ciSup (Set.finite_range _).bddAbove m).trans hsup
    refine ⟨OMA.P_Erdos647_erdos_647_R7_H1.four_dvd_of_bound hn24 hall, fun k hk1 hklt => ?_⟩
    have hkn : k < n := hklt.trans (OMA.P_Erdos647_erdos_647_R7_H1.two_sqrt_lt_self hn24)
    have hm := hall ⟨n - k, by omega⟩
    dsimp only at hm
    omega
  · rintro ⟨_, hwin⟩
    refine ciSup_le fun m => ?_
    by_cases hm0 : (m : ℕ) = 0
    · rw [hm0]
      simp [ArithmeticFunction.sigma_apply]
    · let k : ℕ := n - (m : ℕ)
      have hk1 : 1 ≤ k := by omega
      have hm_eq : (m : ℕ) = n - k := by omega
      by_cases hlt : k < 2 * Nat.sqrt n
      · have hwk := hwin k hk1 hlt
        rw [← hm_eq] at hwk
        omega
      · have hbd := OMA.P_Erdos647_erdos_647_R7_H1.sigma_zero_le_two_mul_sqrt (m : ℕ)
        have hsqrt_le : Nat.sqrt (m : ℕ) ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (le_of_lt m.isLt)
        omega
