import OMAReductions.R_oeis_a333122_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a333122_R1.H2 := by
  unfold OMA.R_oeis_a333122_R1.H2
  refine ⟨2304, fun t ht => ?_⟩
  have h6 : 6 ≤ t ^ 6 := by
    have h : 2 ^ 6 ≤ t ^ 6 := Nat.pow_le_pow_left (by omega) 6
    norm_num at h
    omega
  refine le_trans (Finset.card_le_card (t := (Finset.range 24 ×ˢ Finset.range (8 * t ^ 3) ×ˢ
      Finset.range (6 * t + 6)).image (fun x : ℕ × ℕ × ℕ => (x.2.1 ^ x.2.2 - x.1) / 30)) ?_) ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hk2⟩, r, hr, hpp, hnp⟩ := hk
    have hr23 : r ≤ 23 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    obtain ⟨p, j, hp, hj, hpj⟩ := (isPrimePow_nat_iff _).mp hpp
    have hj2 : 2 ≤ j := by
      by_contra hcon
      have hj1 : j = 1 := by omega
      subst hj1
      rw [pow_one] at hpj
      exact hnp (hpj ▸ hp)
    have hlt : p ^ j < 64 * t ^ 6 := by omega
    have hp2 : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
    have hpb : p < 8 * t ^ 3 := by
      by_contra hcon
      have hcon' : 8 * t ^ 3 ≤ p := Nat.le_of_not_lt hcon
      have h1 : (8 * t ^ 3) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hcon' 2
      have h2 : (8 * t ^ 3) ^ 2 = 64 * t ^ 6 := by ring
      omega
    have hjb : j < 6 * t + 6 := by
      by_contra hcon
      have hcon' : 6 * t + 6 ≤ j := Nat.le_of_not_lt hcon
      have h1 : 2 ^ (6 * t + 6) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hcon'
      have h2 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
      have h3 : t ^ 6 ≤ (2 ^ t) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 6
      have h4 : 2 ^ (6 * t + 6) = 64 * (2 ^ t) ^ 6 := by
        rw [mul_comm 6 t, pow_add, pow_mul]
        ring
      omega
    rw [Finset.mem_image]
    refine ⟨(r, p, j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, hpb, hjb⟩
    · show (p ^ j - r) / 30 = k
      omega
  · refine le_trans Finset.card_image_le ?_
    simp only [Finset.card_product, Finset.card_range]
    have h34 : t ^ 3 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h45 : 2304 * t ^ 4 ≤ t * t ^ 4 := Nat.mul_le_mul_right _ ht
    have e1 : 24 * (8 * t ^ 3 * (6 * t + 6)) = 1152 * t ^ 4 + 1152 * t ^ 3 := by ring
    have e2 : t ^ 5 = t * t ^ 4 := by ring
    rw [e1, e2]
    omega
