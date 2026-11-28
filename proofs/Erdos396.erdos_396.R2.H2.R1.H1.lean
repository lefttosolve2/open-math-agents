import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1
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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1.H1 := by
  classical
  intro n p r hp hdig
  let q := p ^ r
  have hq : 0 < q := pow_pos hp.pos r
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have h2 : n / q = p * ((n / q) / p) + (n / q) % p := (Nat.div_add_mod (n / q) p).symm
  have hmod_q : n % q < q := Nat.mod_lt n hq
  have hmod_p : (n / q) % p < p := Nat.mod_lt (n / q) hp.pos
  have hlt : q * ((n / q) % p) + n % q < q * p := by
    have : q * ((n / q) % p) ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
    have : q * (p - 1) + q = q * p := by
      calc q * (p - 1) + q = q * ((p - 1) + 1) := by ring
        _ = q * p := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hdecomp : n = (q * ((n / q) % p) + n % q) + (q * p) * ((n / q) / p) := by
    conv_lhs => rw [h1, h2]
    ring
  have hrem : n % (q * p) = q * ((n / q) % p) + n % q := by
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [pow_succ]
    change q * p ≤ 2 * (n % (q * p))
    rw [hrem]
    have hdig' : p ≤ 2 * ((n / q) % p) := hdig
    have hmul : q * p ≤ q * (2 * ((n / q) % p)) := Nat.mul_le_mul_left q hdig'
    have heq : q * (2 * ((n / q) % p)) = 2 * (q * ((n / q) % p)) := by ring
    omega
  have h2n : p ^ (r + 1) ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
  have hj_le : r + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt h2n
  have hmem : r + 1 ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun i => p ^ i ≤ 2 * (n % p ^ i)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj_le⟩, hcarry⟩
  have hpos : 1 ≤ n.centralBinom.factorization p :=
    (Finset.one_le_card.mpr ⟨r + 1, hmem⟩).trans (kummer_carry_le_centralBinom hp)
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').mpr hpos
