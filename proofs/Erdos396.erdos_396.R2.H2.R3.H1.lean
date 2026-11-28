import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3
import Mathlib

private lemma kummer_carry_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      n.centralBinom.factorization p := by
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  have hset : (Finset.Icc 1 (Nat.log p (n + n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
    omega
  rw [hset]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3.H1 := by
  classical
  intro n p j hp hj1 hjump
  have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by
    by_contra! hlt
    have hdiv_eq : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
      have h1 := (Nat.div_add_mod n (p ^ j)).symm
      calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := congrArg (2 * ·) h1
        _ = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by ring
    have hq_eq : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
      rw [hdiv_eq, Nat.add_mul_div_left _ _ (pow_pos hp.pos j), Nat.div_eq_of_lt hlt, zero_add]
    omega
  have h2n : p ^ j ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  have hj_le : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt h2n
  have hmem : j ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun i => p ^ i ≤ 2 * (n % p ^ i)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj_le⟩, hcarry⟩
  have hpos : 1 ≤ n.centralBinom.factorization p :=
    (Finset.one_le_card.mpr ⟨j, hmem⟩).trans (kummer_carry_le_centralBinom hp)
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mpr hpos
