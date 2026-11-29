import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R3.H1
-/

namespace OMA.Proof_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3_H1

private lemma carry_indicator (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hm : 0 < p ^ j := pow_pos hp j
  set m := p ^ j
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hlt : n % m < m := Nat.mod_lt n hm
  have h2n : 2 * n = m * (2 * (n / m)) + 2 * (n % m) := by linarith
  split_ifs with h
  · have h2n' : 2 * n = m * (2 * (n / m) + 1) + (2 * (n % m) - m) := by
      have h1 : m * (2 * (n / m) + 1) = m * (2 * (n / m)) + m := by ring
      omega
    have hrem : 2 * (n % m) - m < m := by omega
    have hq : (2 * n) / m = 2 * (n / m) + 1 := by
      rw [h2n', Nat.mul_add_div hm, Nat.div_eq_of_lt hrem, add_zero]
    omega
  · have hrem : 2 * (n % m) < m := by omega
    have hq : (2 * n) / m = 2 * (n / m) := by
      rw [h2n, Nat.mul_add_div hm, Nat.div_eq_of_lt hrem, add_zero]
    omega

private lemma kummer_eq (p m : ℕ) (hp : p.Prime) :
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card =
      m.centralBinom.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def m.centralBinom hp]
  have hcb_mul : m.centralBinom * (m.factorial * m.factorial) = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [Nat.centralBinom, show 2 * m - m = m by omega, mul_assoc] using h
  have hval_sum : padicValNat p m.centralBinom + 2 * padicValNat p m.factorial =
      padicValNat p (2 * m).factorial := by
    have hcb0 : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
    have hf0 : m.factorial ≠ 0 := Nat.factorial_ne_zero m
    have h1 := congr_arg (padicValNat p) hcb_mul
    rw [padicValNat.mul hcb0 (mul_ne_zero hf0 hf0), padicValNat.mul hf0 hf0] at h1
    omega
  have hleg2m : padicValNat p (2 * m).factorial =
      ∑ j ∈ Finset.Ico 1 (2 * m + 1), (2 * m) / p ^ j := by
    have hlt : Nat.log p (2 * m) < 2 * m + 1 :=
      lt_of_le_of_lt (Nat.log_le_self p (2 * m)) (Nat.lt_succ_self _)
    exact padicValNat_factorial hlt
  have hlegm : padicValNat p m.factorial =
      ∑ j ∈ Finset.Ico 1 (2 * m + 1), m / p ^ j := by
    have hlt : Nat.log p m < 2 * m + 1 :=
      lt_of_le_of_lt (Nat.log_le_self p m) (by omega)
    exact padicValNat_factorial hlt
  have hterm_le : ∀ j ∈ Finset.Ico 1 (2 * m + 1), 2 * (m / p ^ j) ≤ (2 * m) / p ^ j := by
    intro j _
    have hm_pos : 0 < p ^ j := pow_pos hp.pos j
    have h1 : p ^ j * (2 * (m / p ^ j)) ≤ 2 * m := by
      have := Nat.mul_div_le m (p ^ j)
      linarith
    exact (Nat.le_div_iff_mul_le hm_pos).mpr (by linarith)
  have hdiff_sum : ∑ j ∈ Finset.Ico 1 (2 * m + 1), ((2 * m) / p ^ j - 2 * (m / p ^ j)) +
      2 * (∑ j ∈ Finset.Ico 1 (2 * m + 1), m / p ^ j) =
      ∑ j ∈ Finset.Ico 1 (2 * m + 1), (2 * m) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hterm_le j hj)
  rw [Finset.card_filter]
  have hcongr : ∑ j ∈ Finset.Ico 1 (2 * m + 1), (if p ^ j ≤ 2 * (m % p ^ j) then 1 else 0) =
      ∑ j ∈ Finset.Ico 1 (2 * m + 1), ((2 * m) / p ^ j - 2 * (m / p ^ j)) :=
    Finset.sum_congr rfl fun j _ => (carry_indicator p m j hp.pos).symm
  rw [hcongr]
  rw [hleg2m, hlegm] at hval_sum
  omega

private lemma main_proof : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3.H1 := by
  intro k n i p hkn hik hp hkp hdvd h2n hp2i
  have hle1 : (n - i).factorization p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ (n - i).factorization p := by omega
    have hp2dvd : p ^ 2 ∣ n - i := dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd (n - i) p)
    have hpos : 0 < n - i := by omega
    have := Nat.le_of_dvd hpos hp2dvd
    omega
  have hmod : n % p = i := by
    rcases hdvd with ⟨m, hm⟩
    have hne : n = p * m + i := by omega
    rw [hne, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hcarry : p ^ 1 ≤ 2 * (n % p ^ 1) := by simpa [hmod] using hp2i
  have hmem : 1 ∈ (Finset.Ico 1 (2 * n + 1)).filter (fun r => p ^ r ≤ 2 * (n % p ^ r)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hcarry⟩
  have hge1 : 1 ≤ n.centralBinom.factorization p := by
    rw [← kummer_eq p n hp]
    exact Finset.card_pos.mpr ⟨1, hmem⟩
  omega

end OMA.Proof_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3.H1 := OMA.Proof_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3_H1.main_proof
