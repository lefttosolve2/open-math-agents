import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2.H1 := by
  classical
  intro p i v m hp hi hv
  have hpv_le : p ≤ p ^ v := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv
  have hpv2 : 2 ≤ p ^ v := le_trans hp.two_le hpv_le
  have hmod_add : ∀ k : ℕ, (p ^ v * m + i) % p ^ (v + k) = p ^ v * (m % p ^ k) + i := by
    intro k
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hmk_lt : m % p ^ k < p ^ k := Nat.mod_lt m hpk_pos
    have hrem_lt : p ^ v * (m % p ^ k) + i < p ^ (v + k) := by
      have h1 : m % p ^ k + 1 ≤ p ^ k := hmk_lt
      calc p ^ v * (m % p ^ k) + i
          < p ^ v * (m % p ^ k) + p ^ v := by omega
        _ = p ^ v * (m % p ^ k + 1) := by ring
        _ ≤ p ^ v * p ^ k := Nat.mul_le_mul_left _ h1
        _ = p ^ (v + k) := (pow_add p v k).symm
    have hdecomp : p ^ v * m + i = (p ^ v * (m % p ^ k) + i) + p ^ (v + k) * (m / p ^ k) := by
      have hm := (Nat.div_add_mod m (p ^ k)).symm
      calc p ^ v * m + i
          = p ^ v * (p ^ k * (m / p ^ k) + m % p ^ k) + i := congrArg (fun x => p ^ v * x + i) hm
        _ = (p ^ v * (m % p ^ k) + i) + (p ^ v * p ^ k) * (m / p ^ k) := by ring
        _ = (p ^ v * (m % p ^ k) + i) + p ^ (v + k) * (m / p ^ k) := by rw [pow_add]
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  have hcarry_iff : ∀ k : ℕ,
      p ^ (v + k) ≤ 2 * ((p ^ v * m + i) % p ^ (v + k)) ↔ p ^ k ≤ 2 * (m % p ^ k) := by
    intro k
    rw [hmod_add k, pow_add]
    constructor
    · intro hge
      by_contra hlt
      have hle1 : 2 * (m % p ^ k) + 1 ≤ p ^ k := by omega
      have hub : 2 * (p ^ v * (m % p ^ k) + i) < p ^ v * p ^ k := by
        calc 2 * (p ^ v * (m % p ^ k) + i)
            = p ^ v * (2 * (m % p ^ k)) + 2 * i := by ring
          _ < p ^ v * (2 * (m % p ^ k)) + p ^ v := by omega
          _ = p ^ v * (2 * (m % p ^ k) + 1) := by ring
          _ ≤ p ^ v * p ^ k := Nat.mul_le_mul_left _ hle1
      omega
    · intro hge
      calc p ^ v * p ^ k
          ≤ p ^ v * (2 * (m % p ^ k)) := Nat.mul_le_mul_left _ hge
        _ = 2 * (p ^ v * (m % p ^ k)) := by ring
        _ ≤ 2 * (p ^ v * (m % p ^ k) + i) := by omega
  symm
  refine Finset.card_bij (fun k _ => v + k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    obtain ⟨⟨hk1, hk_ub⟩, hk_c⟩ := hk
    have hm1 : 1 ≤ m := by omega
    have hv_lt : v < p ^ v := v.lt_pow_self hp.one_lt
    have hv_le : v + 1 ≤ p ^ v * m := by
      calc v + 1 ≤ p ^ v := hv_lt
        _ = p ^ v * 1 := (mul_one _).symm
        _ ≤ p ^ v * m := Nat.mul_le_mul_left _ hm1
    have hk_le : k ≤ p ^ v * m := by
      calc k ≤ 2 * m := by omega
        _ ≤ p ^ v * m := Nat.mul_le_mul_right m hpv2
    refine ⟨⟨by omega, by omega⟩, (hcarry_iff k).mpr hk_c⟩
  · intro k1 _ k2 _ heq
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨⟨hj1, _⟩, hj_c⟩ := hj
    have hvj : v < j := by
      by_contra hle
      push_neg at hle
      obtain ⟨c, hc⟩ : p ^ j ∣ p ^ v * m := (Nat.pow_dvd_pow p hle).trans (dvd_mul_right _ _)
      have hpj_ge : p ≤ p ^ j := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      have hi_lt : i < p ^ j := lt_of_lt_of_le (by omega) hpj_ge
      have hmod_i : (p ^ v * m + i) % p ^ j = i := by
        have hrew : p ^ v * m + i = i + p ^ j * c := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi_lt]
      rw [hmod_i] at hj_c
      omega
    refine ⟨j - v, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hjk : v + (j - v) = j := by omega
    have hc_k : p ^ (j - v) ≤ 2 * (m % p ^ (j - v)) := by
      apply (hcarry_iff (j - v)).mp
      rwa [hjk]
    have hlt_pow : j - v < p ^ (j - v) := (j - v).lt_pow_self hp.one_lt
    have hmod_le : m % p ^ (j - v) ≤ m := Nat.mod_le m _
    exact ⟨⟨by omega, by omega⟩, hc_k⟩
