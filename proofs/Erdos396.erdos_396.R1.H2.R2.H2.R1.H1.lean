import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1.H1 := by
  classical
  intro p n hp h2r
  let m := n / p
  let r := n % p
  have hn_eq : n = r + p * m := by
    dsimp [m, r]
    rw [add_comm]
    exact (Nat.div_add_mod n p).symm
  have hr_lt : r < p := Nat.mod_lt n hp.pos
  have hstep : ∀ i : ℕ, p ^ (i + 1) ≤ 2 * (n % p ^ (i + 1)) ↔ p ^ i ≤ 2 * (m % p ^ i) := by
    intro i
    let q := p ^ i
    have hq : 0 < q := pow_pos hp.pos i
    have hm_eq : m = m % q + q * (m / q) := by
      rw [add_comm]
      exact (Nat.div_add_mod m q).symm
    have hn_decomp : n = (r + p * (m % q)) + (p * q) * (m / q) := by
      calc n = r + p * m := hn_eq
        _ = r + p * (m % q + q * (m / q)) := congrArg (fun x => r + p * x) hm_eq
        _ = (r + p * (m % q)) + (p * q) * (m / q) := by ring
    have hlt_pq : r + p * (m % q) < p * q := by
      have hm_lt : m % q < q := Nat.mod_lt m hq
      have hle1 : p * (m % q) + p ≤ p * q := by
        calc p * (m % q) + p = p * (m % q + 1) := by ring
          _ ≤ p * q := Nat.mul_le_mul_left p hm_lt
      omega
    have hn_mod : n % p ^ (i + 1) = r + p * (m % q) := by
      rw [pow_succ']
      conv_lhs => rw [hn_decomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_pq]
    have hdist : 2 * (r + p * (m % q)) = 2 * r + p * (2 * (m % q)) := by ring
    rw [hn_mod, pow_succ']
    change p * q ≤ 2 * (r + p * (m % q)) ↔ q ≤ 2 * (m % q)
    rw [hdist]
    have h2r' : 2 * r < p := h2r
    constructor
    · intro hle
      by_contra! hlt
      have hbound : p * (2 * (m % q)) + p ≤ p * q := by
        calc p * (2 * (m % q)) + p = p * (2 * (m % q) + 1) := by ring
          _ ≤ p * q := Nat.mul_le_mul_left p hlt
      omega
    · intro hle
      have hmul : p * q ≤ p * (2 * (m % q)) := Nat.mul_le_mul_left p hle
      omega
  refine (Finset.card_bij (fun i _ => i + 1) ?_ ?_ ?_).symm
  · intro i hi
    obtain ⟨hi_mem, hi_c⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi_mem
    have hc' : p ^ (i + 1) ≤ 2 * (n % p ^ (i + 1)) := (hstep i).mpr hi_c
    have h2n : p ^ (i + 1) ≤ 2 * n := hc'.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_log_of_pow_le hp.one_lt h2n⟩, hc'⟩
  · intro a _ b _ hab
    omega
  · intro j hj
    obtain ⟨hj_mem, hj_c⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj_mem
    have hj_ne1 : j ≠ 1 := by
      rintro rfl
      simp only [pow_one] at hj_c
      omega
    have hj2 : 2 ≤ j := by omega
    refine ⟨j - 1, ?_, by omega⟩
    have hj_eq : j - 1 + 1 = j := by omega
    have hc_m : p ^ (j - 1) ≤ 2 * (m % p ^ (j - 1)) := (hstep (j - 1)).mp (by rwa [hj_eq])
    have h2m : p ^ (j - 1) ≤ 2 * m := hc_m.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m _))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_log_of_pow_le hp.one_lt h2m⟩, hc_m⟩
