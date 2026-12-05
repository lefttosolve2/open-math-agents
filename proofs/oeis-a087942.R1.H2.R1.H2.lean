import OMAReductions.R_oeis_a087942_R1_H2_R1

-- Step oeis-a087942.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a087942.R1.H2.R1
-- Credit: @asefal
-- H2 := ∀ m : ℕ, 10 ^ 12 ≤ m →     2 * (((Finset.range (m + 1)).filter       (fun a => IsPrimePow a ∧ ¬ a.Prime)).card : ℝ) *         Real.log (m : ℝ) ^ 2 < (m : ℝ) / 2
--
-- A proper prime power a = q^k ≤ m has q ≤ √m and 2 ≤ k ≤ log₂ m, so there are at most
-- (√m + 1)(log₂ m + 1) of them; with log m < log₂ m + 1 the claim reduces to the
-- natural-number inequality 4(√m + 1)(t + 1)³ < m, t = ⌊log₂ m⌋ ≥ 39.

namespace OMA.P_oeis_a087942_R1_H2_R1_H2

private theorem pow_bound : ∀ u : ℕ, 19 ≤ u → 64 * (u + 1) ^ 3 ≤ 2 ^ u := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have : (u + 1 + 1) ^ 3 ≤ 2 * (u + 1) ^ 3 := by nlinarith [sq_nonneg (u : ℕ)]
    have h2 : 2 ^ (u + 1) = 2 ^ u * 2 := pow_succ 2 u
    linarith

private theorem card_le (m : ℕ) :
    ((Finset.range (m + 1)).filter (fun a => IsPrimePow a ∧ ¬ a.Prime)).card ≤
      (Nat.sqrt m + 1) * (Nat.log 2 m + 1) := by
  classical
  calc _ ≤ ((Finset.range (Nat.sqrt m + 1) ×ˢ Finset.range (Nat.log 2 m + 1)).image
            (fun p : ℕ × ℕ => p.1 ^ p.2)).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        obtain ⟨ham, ⟨q, k, hq, hk, rfl⟩, hnp⟩ := ha
        have hq' := hq.nat_prime
        have hk2 : 2 ≤ k := by
          by_contra h
          have : k = 1 := by omega
          subst this
          exact hnp (by simpa using hq')
        have hle : q ^ k ≤ m := by omega
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
        refine ⟨(q, k), ⟨?_, ?_⟩, rfl⟩
        · have : q * q ≤ m := by
            calc q * q = q ^ 2 := by ring
              _ ≤ q ^ k := Nat.pow_le_pow_right hq'.pos hk2
              _ ≤ m := hle
          have := Nat.le_sqrt.mpr this
          omega
        · have h2 : 2 ^ k ≤ m :=
            (Nat.pow_le_pow_left hq'.two_le k).trans hle
          have := Nat.le_log_of_pow_le (by norm_num) h2
          omega
    _ ≤ _ := Finset.card_image_le.trans (by simp)

private theorem H2_aux : ∀ m : ℕ, 10 ^ 12 ≤ m →
    2 * (((Finset.range (m + 1)).filter
      (fun a => IsPrimePow a ∧ ¬ a.Prime)).card : ℝ) *
        Real.log (m : ℝ) ^ 2 < (m : ℝ) / 2 := by
  intro m hm
  set s := Nat.sqrt m
  set t := Nat.log 2 m
  have hm0 : m ≠ 0 := by omega
  -- t ≥ 39
  have ht : 39 ≤ t := Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) hm)
  -- s ≥ 2^(t/2)
  have hs : 2 ^ (t / 2) ≤ s := by
    apply Nat.le_sqrt.mpr
    calc 2 ^ (t / 2) * 2 ^ (t / 2) = 2 ^ (2 * (t / 2)) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ m := Nat.pow_log_le_self 2 hm0
  have hss : s * s ≤ m := Nat.sqrt_le m
  have hpb := pow_bound (t / 2) (by omega)
  -- 8 (t+1)^3 ≤ s
  have h8 : 8 * (t + 1) ^ 3 ≤ s := by
    have : (t + 1) ^ 3 ≤ 8 * (t / 2 + 1) ^ 3 := by
      have : t + 1 ≤ 2 * (t / 2 + 1) := by omega
      calc (t + 1) ^ 3 ≤ (2 * (t / 2 + 1)) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * (t / 2 + 1) ^ 3 := by ring
    omega
  have hs2 : 2 ≤ s := by
    have : 1 ≤ (t + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  -- key Nat inequality
  have hkey : 4 * (s + 1) * (t + 1) * (t + 1) ^ 2 < m := by
    have h1 : 4 * (s + 1) * (t + 1) * (t + 1) ^ 2 = (s + 1) * (4 * (t + 1) ^ 3) := by ring
    rw [h1]
    have : (s + 1) * (4 * (t + 1) ^ 3) ≤ (s + 1) * (s / 2) := by
      apply Nat.mul_le_mul_left; omega
    have : (s + 1) * (s / 2) < s * s := by
      have : s / 2 * 2 ≤ s := Nat.div_mul_le_self s 2
      nlinarith
    omega
  -- log bound
  have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlog : Real.log (m : ℝ) < (t + 1 : ℝ) := by
    have hlt : (m : ℝ) < 2 ^ (t + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    calc Real.log (m : ℝ) < Real.log ((2 : ℝ) ^ (t + 1)) := Real.log_lt_log hmpos hlt
      _ = (t + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
      _ < (t + 1 : ℕ) * 1 := by
          apply mul_lt_mul_of_pos_left (by have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num); linarith)
          positivity
      _ = (t + 1 : ℝ) := by push_cast; ring
  have hcard := card_le m
  have hcardR : (((Finset.range (m + 1)).filter
      (fun a => IsPrimePow a ∧ ¬ a.Prime)).card : ℝ) ≤ ((s + 1) * (t + 1) : ℕ) := by
    exact_mod_cast hcard
  have hkeyR : (4 * (s + 1) * (t + 1) * (t + 1) ^ 2 : ℕ) < (m : ℝ) := by exact_mod_cast hkey
  push_cast at hcardR hkeyR
  have hsq : Real.log (m : ℝ) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 := by
    exact pow_le_pow_left₀ hlog0 hlog.le 2
  have hc0 : (0 : ℝ) ≤ (((Finset.range (m + 1)).filter
      (fun a => IsPrimePow a ∧ ¬ a.Prime)).card : ℝ) := by positivity
  calc 2 * (((Finset.range (m + 1)).filter
      (fun a => IsPrimePow a ∧ ¬ a.Prime)).card : ℝ) * Real.log (m : ℝ) ^ 2
      ≤ 2 * (((s : ℝ) + 1) * ((t : ℝ) + 1)) * ((t : ℝ) + 1) ^ 2 := by
        gcongr
    _ < (m : ℝ) / 2 := by linarith

end OMA.P_oeis_a087942_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a087942_R1_H2_R1.H2 :=
  OMA.P_oeis_a087942_R1_H2_R1_H2.H2_aux
