import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-! Kummer: `v_p` of the central binomial is at most the sum of the base-`p` carries of `X + X`. -/

open Finset Nat

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p X hp
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p := hp.pos
  have hfloor : ∀ j,
      (2 * X) / p ^ j - 2 * (X / p ^ j) =
        if p ^ j ≤ 2 * (X % p ^ j) then 1 else 0 := by
    intro j
    have hpow : 0 < p ^ j := pow_pos hpos j
    set q : ℕ := X / p ^ j
    set r : ℕ := X % p ^ j
    have hr : r < p ^ j := mod_lt X hpow
    have hX : p ^ j * q + r = X := div_add_mod X (p ^ j)
    have h2X : 2 * X = 2 * r + p ^ j * (2 * q) := by
      calc
        2 * X = 2 * (p ^ j * q + r) := by rw [hX]
        _ = 2 * (p ^ j * q) + 2 * r := by rw [mul_add]
        _ = p ^ j * (2 * q) + 2 * r := by rw [mul_left_comm]
        _ = 2 * r + p ^ j * (2 * q) := by rw [add_comm]
    have hdiv : (2 * X) / p ^ j = (2 * r) / p ^ j + 2 * q := by
      rw [h2X]; exact add_mul_div_left (2 * r) (2 * q) hpow
    have hdiff : (2 * X) / p ^ j - 2 * (X / p ^ j) = (2 * r) / p ^ j := by
      rw [hdiv]; simp [q]
    have hlt : 2 * r < 2 * p ^ j := mul_lt_mul_of_pos_left hr (by decide : 0 < 2)
    rw [hdiff]
    split_ifs with hcarry
    · have hge : 1 ≤ (2 * r) / p ^ j :=
        (le_div_iff_mul_le hpow).2 (by simpa [one_mul] using hcarry)
      have hltDiv : (2 * r) / p ^ j < 2 :=
        (div_lt_iff_lt_mul hpow).2 (by simpa [mul_comm] using hlt)
      omega
    · exact div_eq_of_lt (by omega)
  rw [factorization_def _ hp, centralBinom_eq_two_mul_choose, two_mul]
  have hb : log p (X + X) < log p (X + X) + 1 := lt_succ_self _
  rw [padicValNat_choose' hb]
  have hsum :
      ∑ j ∈ Icc 1 (log p (X + X)), ((X + X) / p ^ j - 2 * (X / p ^ j)) =
        ((Icc 1 (log p (X + X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    simp_rw [← two_mul, hfloor]
    simp [sum_boole]
  have hset :
      (Icc 1 (log p (X + X))).filter (fun j => p ^ j ≤ 2 * (X % p ^ j)) =
        ({i ∈ Ico 1 (log p (X + X) + 1) | p ^ i ≤ X % p ^ i + X % p ^ i} : Finset ℕ) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hcarry⟩
      exact ⟨⟨hlo, Nat.lt_succ_of_le hhi⟩, by simpa [two_mul] using hcarry⟩
    · rintro ⟨⟨hlo, hhi⟩, hcarry⟩
      exact ⟨⟨hlo, Nat.le_of_lt_succ hhi⟩, by simpa [two_mul] using hcarry⟩
  rw [hsum, hset]
