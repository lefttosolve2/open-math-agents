import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R1

/-!
Discharges `k = 1` unconditionally via Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`),
proves `Squarefree n` from `0 < n` and prime-square avoidance up to `n`, and for `k ≥ 2` extracts
the maximal `m` with `(2 * m) ^ k ≤ x`, aligns to `t = x / m + 1` in `[m^(k-1), 4^k * m^(k-1)]`,
and lifts the block witness `y = t * m + d ∈ (x, x + 2m]` back to `(y - x) ^ k ≤ x`.
-/

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1

private lemma squarefree_of_no_prime_sq_208 {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p * p ≤ n → ¬ p * p ∣ n) : Squarefree n := by
  intro d hd
  by_contra hnu
  have hd_ne0 : d ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at hd; omega
  have hd_ne1 : d ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd_ne1
  have hpd : p ∣ d := Nat.minFac_dvd d
  have hpp : p * p ∣ n := (Nat.mul_dvd_mul hpd hpd).trans hd
  exact h p hp (Nat.le_of_dvd hn hpp) hpp

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1.H1 := by
  intro h2 k hk1
  by_cases hk2 : 2 ≤ k
  · obtain ⟨M, hM⟩ := h2 k hk2
    let M₁ : ℕ := max M 1
    refine ⟨(2 * M₁) ^ k, fun x hx => ?_⟩
    have hM₁_pos : 1 ≤ M₁ := le_max_right M 1
    let m : ℕ := Nat.findGreatest (fun u => (2 * u) ^ k ≤ x) x
    have hm_ge_M₁ : M₁ ≤ m := by
      have hM₁_le_x : M₁ ≤ x := by
        have h1 : M₁ ≤ 2 * M₁ := by omega
        have h2' : 2 * M₁ ≤ (2 * M₁) ^ k := Nat.le_self_pow (by omega : k ≠ 0) (2 * M₁)
        omega
      exact Nat.le_findGreatest hM₁_le_x hx
    have hm_ge_M : M ≤ m := le_trans (le_max_left M 1) hm_ge_M₁
    have hm_pos : 1 ≤ m := le_trans hM₁_pos hm_ge_M₁
    have hm_sat : (2 * m) ^ k ≤ x :=
      Nat.findGreatest_spec (P := fun u => (2 * u) ^ k ≤ x) (Nat.zero_le x)
        (by simp [show k ≠ 0 by omega])
    have hx_lt_succ : x < (2 * (m + 1)) ^ k := by
      by_contra hge
      push Not at hge
      have hle_x : m + 1 ≤ x := by
        have h1 : m + 1 ≤ 2 * (m + 1) := by omega
        have h2' : 2 * (m + 1) ≤ (2 * (m + 1)) ^ k := Nat.le_self_pow (by omega : k ≠ 0) _
        omega
      have := Nat.le_findGreatest (P := fun u => (2 * u) ^ k ≤ x) hle_x hge
      omega
    have hx_lt_4m : x < (4 * m) ^ k := by
      have hle : 2 * (m + 1) ≤ 4 * m := by omega
      exact lt_of_lt_of_le hx_lt_succ (Nat.pow_le_pow_left hle k)
    let t : ℕ := x / m + 1
    have hpow_split : m ^ k = m ^ (k - 1) * m := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have ht_lo : m ^ (k - 1) ≤ t := by
      have h1 : m ^ k ≤ x := le_trans (Nat.pow_le_pow_left (by omega : m ≤ 2 * m) k) hm_sat
      rw [hpow_split] at h1
      have h2' : m ^ (k - 1) ≤ x / m := (Nat.le_div_iff_mul_le (by omega)).mpr h1
      dsimp only [t]; omega
    have ht_hi : t ≤ 4 ^ k * m ^ (k - 1) := by
      have h4pow : (4 * m) ^ k = (4 ^ k * m ^ (k - 1)) * m := by
        rw [Nat.mul_pow, hpow_split, mul_assoc]
      rw [h4pow] at hx_lt_4m
      have hdiv_lt : x / m < 4 ^ k * m ^ (k - 1) := (Nat.div_lt_iff_lt_mul (by omega)).mpr hx_lt_4m
      dsimp only [t]; omega
    obtain ⟨d, hd1, hdm, hnosq⟩ := hM m hm_ge_M t ht_lo ht_hi
    have htm_gt_x : x < t * m := by
      have hdm' := Nat.div_add_mod x m
      have hmod := Nat.mod_lt x (by omega : 0 < m)
      have hmul : t * m = m * (x / m) + m := by dsimp only [t]; ring
      omega
    have htm_le : t * m ≤ x + m := by
      have hle : m * (x / m) ≤ x := Nat.mul_div_le x m
      have hmul : t * m = m * (x / m) + m := by dsimp only [t]; ring
      omega
    refine ⟨t * m + d, by omega,
      OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1.squarefree_of_no_prime_sq_208 (by omega) hnosq, ?_⟩
    have hdiff_le : t * m + d - x ≤ 2 * m := by omega
    exact le_trans (Nat.pow_le_pow_left hdiff_le k) hm_sat
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    refine ⟨1, fun x hx => ?_⟩
    obtain ⟨p, hp, hxp, hp2x⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
    exact ⟨p, hxp, hp.squarefree, by simp; omega⟩
