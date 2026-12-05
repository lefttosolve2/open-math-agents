import OMAReductions.R_Erdos396_erdos_396_R44
import Mathlib

namespace OMA.R44H1Proof

open Nat

lemma cbid {p : ℕ} (N : ℕ) : ((2 * N)!).factorization p =
    (N.centralBinom).factorization p + 2 * (N)!.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
  rw [show 2 * N - N = N by omega] at h
  have hc : N.centralBinom ≠ 0 := (Nat.centralBinom_pos N).ne'
  have hf : (N)! ≠ 0 := Nat.factorial_ne_zero N
  rw [← h, ← Nat.centralBinom_eq_two_mul_choose, Nat.factorization_mul (mul_ne_zero hc hf) hf,
    Nat.factorization_mul hc hf]
  simp only [Finsupp.add_apply]
  ring

lemma scale {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((p * m).centralBinom).factorization p = (m.centralBinom).factorization p := by
  have e1 := cbid (p := p) (p * m)
  have e2 := cbid (p := p) m
  rw [show 2 * (p * m) = p * (2 * m) by ring, Nat.factorization_factorial_mul hp,
    Nat.factorization_factorial_mul hp] at e1
  omega

lemma scale_pow {p : ℕ} (hp : p.Prime) (m : ℕ) : ∀ e : ℕ,
    ((p ^ e * m).centralBinom).factorization p = (m.centralBinom).factorization p
  | 0 => by simp
  | e + 1 => by
    rw [show p ^ (e + 1) * m = p * (p ^ e * m) by ring, scale hp, scale_pow hp m e]

lemma part1a {p : ℕ} (hp : p.Prime) (n : ℕ) : (n.centralBinom).factorization p =
    ((n / p ^ n.factorization p).centralBinom).factorization p := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  exact scale_pow hp _ _

lemma df_ne (k n : ℕ) (hk : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  intro h0
  rw [Nat.descFactorial_eq_zero_iff_lt] at h0
  omega

lemma vsub {p : ℕ} (hp : p.Prime) (j n e : ℕ) (hj : 0 < j) (hjn : j < n) (hje : j < p ^ e)
    (hn : p ^ e ∣ n) : (n - j).factorization p = j.factorization p := by
  have hjd : p ^ j.factorization p ∣ j := Nat.ordProj_dvd j p
  have hae : j.factorization p < e := by
    by_contra hc
    push_neg at hc
    have h1 : p ^ e ∣ j := (pow_dvd_pow p hc).trans hjd
    have := Nat.le_of_dvd hj h1
    omega
  have hnj : n - j ≠ 0 := by omega
  apply le_antisymm
  · by_contra hc
    push_neg at hc
    have h1 : p ^ (j.factorization p + 1) ∣ n - j :=
      (hp.pow_dvd_iff_le_factorization hnj).mpr hc
    have h2 : p ^ (j.factorization p + 1) ∣ n := (pow_dvd_pow p (by omega)).trans hn
    have h3 : p ^ (j.factorization p + 1) ∣ n - (n - j) := Nat.dvd_sub h2 h1
    rw [show n - (n - j) = j by omega] at h3
    have := (hp.pow_dvd_iff_le_factorization hj.ne').mp h3
    omega
  · apply (hp.pow_dvd_iff_le_factorization hnj).mp
    exact Nat.dvd_sub ((pow_dvd_pow p hae.le).trans hn) hjd

lemma part1b {p : ℕ} (hp : p.Prime) (n : ℕ) : ∀ k : ℕ, k < n → k < p ^ n.factorization p →
    (n.descFactorial (k + 1)).factorization p = n.factorization p + (k.factorial).factorization p
  | 0, _, _ => by simp
  | k + 1, hk, hkp => by
    rw [Nat.descFactorial_succ, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (df_ne k n (by omega)),
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero k), Finsupp.add_apply,
      Finsupp.add_apply, part1b hp n k (by omega) (by omega),
      vsub hp (k + 1) n _ (by omega) hk hkp (Nat.ordProj_dvd n p)]
    ring

end OMA.R44H1Proof

open OMA.R44H1Proof in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 := by
  refine ⟨fun p k n hp hk => ⟨part1a hp n, fun hkp => part1b hp n k hk hkp⟩, ?_⟩
  intro k n hk
  refine ⟨fun h => ⟨fun p hp hkp => ?_, h⟩, fun h => h.2⟩
  have hn0 : n ≠ 0 := by omega
  have hle := (Nat.factorization_le_iff_dvd (df_ne k n hk) (Nat.centralBinom_pos n).ne').mpr h p
  rw [part1b hp n k hk hkp, part1a hp n] at hle
  have hm0 : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn0
  have hC : p ^ ((n / p ^ n.factorization p).centralBinom).factorization p ≤
      2 * (n / p ^ n.factorization p) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  have h1 : p ^ (n.factorization p + (k.factorial).factorization p) ≤
      2 * (n / p ^ n.factorization p) :=
    (Nat.pow_le_pow_right hp.pos hle).trans hC
  have hnm : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  generalize n / p ^ n.factorization p = m at h1 hnm
  generalize n.factorization p = e at h1 hnm ⊢
  calc p ^ (2 * e + (k.factorial).factorization p) =
        p ^ e * p ^ (e + (k.factorial).factorization p) := by ring
    _ ≤ p ^ e * (2 * m) := Nat.mul_le_mul_left _ h1
    _ = 2 * (p ^ e * m) := by ring
    _ = 2 * n := by rw [hnm]
