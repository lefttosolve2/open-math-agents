import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1
import Mathlib

/-!
# Pre-verified proof of PR #40392 H1 (`Erdos396.erdos_396.R1.H2.R1.H2.R1.H1`)
Divisibility `18! ∣ centralBinom n`, coprimality `Coprime 18! (q i)`, and pairwise coprimality of `q i`.
Credit: @DPS0340
-/

namespace Scratch40392H1

open Finset

private lemma two_mul_div_eq_carry (n m : ℕ) (hm : 0 < m) :
    (2 * n) / m = 2 * (n / m) + if m ≤ 2 * (n % m) then 1 else 0 := by
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hlt : n % m < m := Nat.mod_lt n hm
  set q := n / m
  set r := n % m
  split_ifs with h
  · have h2 : 2 * n = m * (2 * q + 1) + (2 * r - m) := by
      have : m * (2 * q + 1) = 2 * (m * q) + m := by ring
      omega
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : 2 * r - m < m), add_zero]
  · have h2 : 2 * n = m * (2 * q) + 2 * r := by
      have : m * (2 * q) = 2 * (m * q) := by ring
      omega
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : 2 * r < m), add_zero]

private lemma factorization_centralBinom_eq_carries {p n b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * n) < b) :
    (Nat.centralBinom n).factorization p =
      ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hmul : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n)
    simpa [two_mul, Nat.add_sub_cancel] using h
  have hval_mul :
      padicValNat p n.centralBinom + padicValNat p n.factorial + padicValNat p n.factorial =
        padicValNat p (2 * n).factorial := by
    rw [← padicValNat.mul hcb_pos.ne' hfac_pos.ne',
        ← padicValNat.mul (Nat.mul_pos hcb_pos hfac_pos).ne' hfac_pos.ne', hmul]
  have hlog_le : Nat.log p n < b := (Nat.log_mono_right (by omega : n ≤ 2 * n)).trans_lt hb
  rw [padicValNat_factorial hb, padicValNat_factorial hlog_le] at hval_mul
  have hsum_eq :
      ∑ j ∈ Ico 1 b, (2 * n) / p ^ j =
        2 * (∑ j ∈ Ico 1 b, n / p ^ j) +
          ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    have hpt : ∀ j ∈ Ico 1 b,
        (2 * n) / p ^ j = 2 * (n / p ^ j) + if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 :=
      fun j _ => two_mul_div_eq_carry n (p ^ j) (pow_pos hp.pos j)
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  rw [Nat.factorization_def _ hp]
  omega

private lemma centralBinom_factorization_ge_of_pow_dvd {p n E : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hdvd : p ^ E ∣ n + 1) : E ≤ n.centralBinom.factorization p := by
  have hle : p ^ E ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hle2 : p ^ E ≤ 2 * n := by omega
  have hlog : E ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle2
  rw [factorization_centralBinom_eq_carries hp (Nat.lt_succ_self _)]
  have hsub : Ico 1 (E + 1) ⊆
      (Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hjE⟩ := Finset.mem_Ico.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
    have hpj_dvd : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    obtain ⟨q, hq⟩ := hpj_dvd
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hpj_ge2 : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    have hn_eq : n = p ^ j * (q - 1) + (p ^ j - 1) := by
      have : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
        calc p ^ j * q = p ^ j * (q - 1 + 1) := by congr 1; omega
          _ = p ^ j * (q - 1) + p ^ j := by ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  calc E = (Ico 1 (E + 1)).card := by simp
    _ ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
        Finset.card_le_card hsub

private lemma prod_Icc_eq_factorial (m : ℕ) : ∏ x ∈ Icc 1 m, x = m.factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, mul_comm, ← ih]
    have h : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.prod_insert (by simp), mul_comm]

private lemma prime_mul_dvd_M {p i : ℕ} (hp : p.Prime) (hp18 : p ≤ 18) (hi : i < 18) :
    p * (i + 1) ∣ 2431 * Nat.factorial 18 := by
  have hi_dvd : i + 1 ∣ Nat.factorial 18 := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
  by_cases h10 : 10 ≤ p
  · have hcases : p = 11 ∨ p = 13 ∨ p = 17 := by
      have hp10 : p ≠ 10 := fun h => by subst h; norm_num at hp
      have hp12 : p ≠ 12 := fun h => by subst h; norm_num at hp
      have hp14 : p ≠ 14 := fun h => by subst h; norm_num at hp
      have hp15 : p ≠ 15 := fun h => by subst h; norm_num at hp
      have hp16 : p ≠ 16 := fun h => by subst h; norm_num at hp
      have hp18' : p ≠ 18 := fun h => by subst h; norm_num at hp
      omega
    have hp2431 : p ∣ 2431 := by
      rcases hcases with rfl | rfl | rfl <;> norm_num
    exact Nat.mul_dvd_mul hp2431 hi_dvd
  · have hp9 : p ≤ 9 := by omega
    let j : ℕ := if i + 1 = p then 2 * p else p
    have hj_mem : j ∈ Icc 1 18 := by
      dsimp [j]; split_ifs <;> simp only [Finset.mem_Icc] <;> have := hp.two_le <;> omega
    have hi_mem : i + 1 ∈ Icc 1 18 := by simp only [Finset.mem_Icc]; omega
    have hj_ne : j ≠ i + 1 := by
      dsimp [j]; split_ifs with h <;> have := hp.pos <;> omega
    have hpj : p ∣ j := by
      dsimp [j]; split_ifs
      · exact dvd_mul_left p 2
      · exact dvd_refl p
    have hpair_dvd : j * (i + 1) ∣ Nat.factorial 18 := by
      rw [← prod_Icc_eq_factorial 18]
      have hsub : ({j, i + 1} : Finset ℕ) ⊆ Icc 1 18 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hj_mem
        · rw [Finset.mem_singleton.mp hx]; exact hi_mem
      have hdvd_prod := Finset.prod_dvd_prod_of_subset _ _ id hsub
      simpa [Finset.prod_pair hj_ne] using hdvd_prod
    have h1 : p * (i + 1) ∣ Nat.factorial 18 :=
      dvd_trans (Nat.mul_dvd_mul_right hpj (i + 1)) hpair_dvd
    exact dvd_mul_of_dvd_right h1 2431

theorem h1 :
    ∀ t : ℕ,
      let M := 2431 * Nat.factorial 18
      let n := M * (t+1) - 1
      let q := fun i : ℕ => M / (i+1) * (t+1) - 1
      Nat.factorial 18 ∣ n.centralBinom ∧
      (∀ i ∈ range 18, Nat.Coprime (Nat.factorial 18) (q i)) ∧
      Set.Pairwise (↑(range 18) : Set ℕ) (Nat.Coprime.onFun q) := by
  intro t
  dsimp only
  set M := 2431 * Nat.factorial 18
  set n := M * (t + 1) - 1
  set q := fun i : ℕ => M / (i + 1) * (t + 1) - 1
  have h18_pos : 0 < Nat.factorial 18 := Nat.factorial_pos 18
  have hM_ge : 2 ≤ M := by
    have : 2 ≤ Nat.factorial 18 := by
      have h2 := Nat.dvd_factorial (by norm_num : 0 < 2) (by norm_num : 2 ≤ 18)
      exact Nat.le_of_dvd h18_pos h2
    dsimp [M]; omega
  have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hn_pos : 1 ≤ n := by omega
  have hn_add : n + 1 = M * (t + 1) := by omega
  have hcop18 : ∀ i ∈ range 18, Nat.Coprime (Nat.factorial 18) (q i) := by
    intro i hi
    have hi18 : i < 18 := Finset.mem_range.mp hi
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne1
    have hp18 : p ≤ 18 := hp.dvd_factorial.mp (dvd_trans hpgcd (Nat.gcd_dvd_left _ _))
    have hpq : p ∣ q i := dvd_trans hpgcd (Nat.gcd_dvd_right _ _)
    have hpm : p * (i + 1) ∣ M := prime_mul_dvd_M hp hp18 hi18
    have hi_dvd_M : i + 1 ∣ M := dvd_trans (dvd_mul_left (i + 1) p) hpm
    have hp_div : p ∣ M / (i + 1) := by
      obtain ⟨c, hc⟩ := hpm
      have hdiv : M / (i + 1) = p * c := by
        rw [hc, mul_assoc, mul_comm (i + 1) c, ← mul_assoc, Nat.mul_div_cancel _ (Nat.succ_pos i)]
      exact ⟨c, hdiv⟩
    have hdiv_pos : 1 ≤ M / (i + 1) := by
      have : i + 1 ≤ M := Nat.le_of_dvd (by omega) hi_dvd_M
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mpr (by omega)
    have hq_add : q i + 1 = M / (i + 1) * (t + 1) := by
      have : 1 ≤ M / (i + 1) * (t + 1) := Nat.mul_pos hdiv_pos (Nat.succ_pos t)
      dsimp [q]; omega
    have hp_q1 : p ∣ q i + 1 := hq_add ▸ dvd_mul_of_dvd_left hp_div (t + 1)
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpq).mp hp_q1
    exact hp.not_dvd_one hp1
  refine ⟨?_, hcop18, ?_⟩
  · rw [← Nat.factorization_le_iff_dvd h18_pos.ne' (Nat.centralBinom_pos n).ne']
    intro p
    by_cases hp : p.Prime
    · have hpE : p ^ ((Nat.factorial 18).factorization p) ∣ n + 1 := by
        rw [hn_add]
        exact dvd_trans (Nat.ordProj_dvd (Nat.factorial 18) p)
          (dvd_mul_of_dvd_left (dvd_mul_left (Nat.factorial 18) 2431) (t + 1))
      exact centralBinom_factorization_ge_of_pow_dvd hp hn_pos hpE
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  · intro i hi j hj hne
    have hi18 : i < 18 := Finset.mem_range.mp hi
    have hj18 : j < 18 := Finset.mem_range.mp hj
    change Nat.Coprime (q i) (q j)
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne1
    have hpqi : p ∣ q i := dvd_trans hpgcd (Nat.gcd_dvd_left _ _)
    have hpqj : p ∣ q j := dvd_trans hpgcd (Nat.gcd_dvd_right _ _)
    have hmul_eq : ∀ k < 18, (k + 1) * (q k + 1) = M * (t + 1) := by
      intro k hk
      have hk_dvd : k + 1 ∣ M := dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.succ_pos k) (by omega)) 2431
      have hdiv_pos : 1 ≤ M / (k + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
        (by have := Nat.le_of_dvd (by omega) hk_dvd; omega)
      have hqk1 : q k + 1 = M / (k + 1) * (t + 1) := by
        have : 1 ≤ M / (k + 1) * (t + 1) := Nat.mul_pos hdiv_pos (Nat.succ_pos t)
        dsimp [q]; omega
      rw [hqk1, ← mul_assoc, Nat.mul_div_cancel' hk_dvd]
    have heq : (i + 1) * (q i + 1) = (j + 1) * (q j + 1) :=
      (hmul_eq i hi18).trans (hmul_eq j hj18).symm
    have hp_le18 : p ≤ 18 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hrel : (i + 1) * q i = (j + 1) * q j + (j - i) := by
          have : (i + 1) * q i + (i + 1) = (j + 1) * q j + (j + 1) := by linarith
          omega
        have hd : p ∣ j - i := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpqj (j + 1))).mp
          (hrel ▸ dvd_mul_of_dvd_right hpqi (i + 1))
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      · have hrel : (j + 1) * q j = (i + 1) * q i + (i - j) := by
          have : (i + 1) * q i + (i + 1) = (j + 1) * q j + (j + 1) := by linarith
          omega
        have hd : p ∣ i - j := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpqi (i + 1))).mp
          (hrel ▸ dvd_mul_of_dvd_right hpqj (j + 1))
        have hle := Nat.le_of_dvd (by omega) hd
        omega
    have hp18_dvd : p ∣ Nat.factorial 18 := hp.dvd_factorial.mpr hp_le18
    have hcop := hcop18 i (Finset.mem_range.mpr hi18)
    have hpg : p ∣ Nat.gcd (Nat.factorial 18) (q i) := Nat.dvd_gcd hp18_dvd hpqi
    rw [hcop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg

end Scratch40392H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H1 := Scratch40392H1.h1
