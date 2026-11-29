import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3
-- Credit: @k-sandhu
-- H1 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3.H1 := by
  intro n p j hp hj hdiv
  have h1 : 2 * (p ^ j * (n / p ^ j)) + p ^ j ≤ p ^ j * ((2 * n) / p ^ j) := by
    calc 2 * (p ^ j * (n / p ^ j)) + p ^ j
        = p ^ j * (2 * (n / p ^ j) + 1) := by ring
      _ ≤ p ^ j * ((2 * n) / p ^ j) := Nat.mul_le_mul_left (p ^ j) hdiv
  have h2 : p ^ j * ((2 * n) / p ^ j) ≤ 2 * (p ^ j * (n / p ^ j)) + (n % p ^ j + n % p ^ j) := by
    calc p ^ j * ((2 * n) / p ^ j)
        ≤ p ^ j * ((2 * n) / p ^ j) + (2 * n) % p ^ j := Nat.le_add_right _ _
      _ = 2 * n := Nat.div_add_mod (2 * n) (p ^ j)
      _ = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [Nat.div_add_mod n (p ^ j)]
      _ = 2 * (p ^ j * (n / p ^ j)) + (n % p ^ j + n % p ^ j) := by ring
  have hpj : p ^ j ≤ n % p ^ j + n % p ^ j := Nat.le_of_add_le_add_left (h1.trans h2)
  have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hle : p ^ j ≤ n + n := by omega
  have hjlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hfac : (Nat.choose (n + n) n).factorization p =
      ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card :=
    Nat.factorization_choose' hp (Nat.lt_succ_self _)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, hpj⟩
  have hpos : 0 < (Nat.choose (n + n) n).factorization p := by
    rw [hfac]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  have hcb : n.centralBinom = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb]
  exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)
