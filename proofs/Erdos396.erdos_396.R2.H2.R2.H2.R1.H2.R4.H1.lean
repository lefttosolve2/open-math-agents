import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H1

Equivalence between a higher base-`p` digit `≥ p/2` and a Kummer carry at position `j ≥ 2`.
-/

namespace OMA.Proof_R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H1

private lemma carry_digit_iff (n p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (h0 : 2 * (n % p) < p) :
    (∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)) ↔
      (∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) := by
  constructor
  · rintro ⟨r, hr1, hdig⟩
    refine ⟨r + 1, by omega, ?_⟩
    have hp_pos : 0 < p ^ r := pow_pos hp.pos r
    have hsplit : n % p ^ (r + 1) = ((n / p ^ r) % p) * p ^ r + n % p ^ r := by
      have h1 : n = p ^ (r + 1) * (n / p ^ (r + 1)) + n % p ^ (r + 1) := (Nat.div_add_mod n (p ^ (r + 1))).symm
      have h2 : n = p ^ r * (n / p ^ r) + n % p ^ r := (Nat.div_add_mod n (p ^ r)).symm
      have h3 : n / p ^ r = p * ((n / p ^ r) / p) + (n / p ^ r) % p := (Nat.div_add_mod (n / p ^ r) p).symm
      have h4 : (n / p ^ r) / p = n / p ^ (r + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have h5 : p ^ (r + 1) = p ^ r * p := pow_succ p r
      have hrem : ((n / p ^ r) % p) * p ^ r + n % p ^ r < p ^ (r + 1) := by
        have hlt1 : (n / p ^ r) % p + 1 ≤ p := Nat.mod_lt _ hp.pos
        have hlt2 : n % p ^ r < p ^ r := Nat.mod_lt _ hp_pos
        calc
          ((n / p ^ r) % p) * p ^ r + n % p ^ r < ((n / p ^ r) % p) * p ^ r + p ^ r := by omega
          _ = ((n / p ^ r) % p + 1) * p ^ r := by ring
          _ ≤ p * p ^ r := Nat.mul_le_mul_right _ hlt1
          _ = p ^ (r + 1) := by rw [pow_succ']
      have heq : n = p ^ (r + 1) * (n / p ^ (r + 1)) + (((n / p ^ r) % p) * p ^ r + n % p ^ r) := by
        have h23 : n = p ^ r * (p * (n / p ^ (r + 1)) + (n / p ^ r) % p) + n % p ^ r := by
          rw [← h4, ← h3]; exact h2
        conv_lhs => rw [h23]
        rw [h5]; ring
      have := congr_arg (· % p ^ (r + 1)) heq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem] at this
      exact this
    have hmul : p ^ (r + 1) ≤ 2 * ((n / p ^ r) % p) * p ^ r := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right (p ^ r) hdig
    rw [hsplit]
    calc p ^ (r + 1) ≤ 2 * ((n / p ^ r) % p * p ^ r) := by linarith
      _ ≤ 2 * ((n / p ^ r) % p * p ^ r + n % p ^ r) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
  · intro hex
    classical
    let j := Nat.find hex
    have hj_spec : 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := Nat.find_spec hex
    have hj_min : ∀ i < j, ¬ (2 ≤ i ∧ p ^ i ≤ 2 * (n % p ^ i)) := fun i hi => Nat.find_min hex hi
    have hj2 : 2 ≤ j := hj_spec.1
    have hj_carry : p ^ j ≤ 2 * (n % p ^ j) := hj_spec.2
    have hprev : 2 * (n % p ^ (j - 1)) < p ^ (j - 1) := by
      rcases eq_or_lt_of_le hj2 with hjeq | hjgt
      · rw [← hjeq]
        simpa using h0
      · have hnot := hj_min (j - 1) (by omega)
        have hge2 : 2 ≤ j - 1 := by omega
        omega
    set r := j - 1
    have hr1 : 1 ≤ r := by omega
    have hj_eq : j = r + 1 := by omega
    rw [hj_eq] at hj_carry
    have hp_pos : 0 < p ^ r := pow_pos hp.pos r
    have hsplit : n % p ^ (r + 1) = ((n / p ^ r) % p) * p ^ r + n % p ^ r := by
      have h2 : n = p ^ r * (n / p ^ r) + n % p ^ r := (Nat.div_add_mod n (p ^ r)).symm
      have h3 : n / p ^ r = p * ((n / p ^ r) / p) + (n / p ^ r) % p := (Nat.div_add_mod (n / p ^ r) p).symm
      have h4 : (n / p ^ r) / p = n / p ^ (r + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have h5 : p ^ (r + 1) = p ^ r * p := pow_succ p r
      have hrem : ((n / p ^ r) % p) * p ^ r + n % p ^ r < p ^ (r + 1) := by
        have hlt1 : (n / p ^ r) % p + 1 ≤ p := Nat.mod_lt _ hp.pos
        have hlt2 : n % p ^ r < p ^ r := Nat.mod_lt _ hp_pos
        calc
          ((n / p ^ r) % p) * p ^ r + n % p ^ r < ((n / p ^ r) % p) * p ^ r + p ^ r := by omega
          _ = ((n / p ^ r) % p + 1) * p ^ r := by ring
          _ ≤ p * p ^ r := Nat.mul_le_mul_right _ hlt1
          _ = p ^ (r + 1) := by rw [pow_succ']
      have heq : n = p ^ (r + 1) * (n / p ^ (r + 1)) + (((n / p ^ r) % p) * p ^ r + n % p ^ r) := by
        have h23 : n = p ^ r * (p * (n / p ^ (r + 1)) + (n / p ^ r) % p) + n % p ^ r := by
          rw [← h4, ← h3]; exact h2
        conv_lhs => rw [h23]
        rw [h5]; ring
      have := congr_arg (· % p ^ (r + 1)) heq
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem] at this
      exact this
    rw [hsplit] at hj_carry
    refine ⟨r, hr1, ?_⟩
    by_contra hlt
    push Not at hlt
    have hle_p : 2 * ((n / p ^ r) % p) + 1 ≤ p := by omega
    have hbound : 2 * (((n / p ^ r) % p) * p ^ r + n % p ^ r) < p ^ (r + 1) := by
      have h1 : 2 * (((n / p ^ r) % p) * p ^ r) + 2 * (n % p ^ r) <
          (2 * ((n / p ^ r) % p) + 1) * p ^ r := by nlinarith
      have h2 : (2 * ((n / p ^ r) % p) + 1) * p ^ r ≤ p * p ^ r :=
        Nat.mul_le_mul_right (p ^ r) hle_p
      rw [pow_succ']
      linarith
    omega

private lemma main_proof : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4.H1 :=
  fun n p hp hp2 h0 => by
    rw [← carry_digit_iff n p hp hp2 h0]
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    constructor
    · rintro ⟨r, hr, hle⟩
      exact ⟨r, hr, by omega⟩
    · rintro ⟨r, hr, hlt⟩
      exact ⟨r, hr, by omega⟩

end OMA.Proof_R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4.H1 :=
  OMA.Proof_R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H1.main_proof
