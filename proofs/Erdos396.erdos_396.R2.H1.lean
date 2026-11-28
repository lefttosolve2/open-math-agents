import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib

/-!
# Pre-verified proof of PR #39760 H1 (`Erdos396.erdos_396.R2.H1`)
Smooth progression `M = ∏_{p ≤ B prime} p^E` controlling small prime valuations in central binomials.
Credit: @DPS0340
-/

namespace Scratch39760H1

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

private lemma factorization_sub_eq_of_pow_dvd {p a b E : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : p ^ E ∣ a + b) (hlt : b.factorization p < E) :
    a.factorization p = b.factorization p := by
  set v := b.factorization p
  have hvb : p ^ v ∣ b := Nat.ordProj_dvd b p
  have hv_le : p ^ v ∣ a + b := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
  have hva : p ^ v ∣ a := (Nat.dvd_add_left hvb).mp hv_le
  have hge : v ≤ a.factorization p := (hp.pow_dvd_iff_le_factorization ha).mp hva
  have hnot : ¬ (v + 1 ≤ a.factorization p) := by
    intro hge1
    have ha1 : p ^ (v + 1) ∣ a := (hp.pow_dvd_iff_le_factorization ha).mpr hge1
    have hab1 : p ^ (v + 1) ∣ a + b := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    have hb1 : p ^ (v + 1) ∣ b := (Nat.dvd_add_right ha1).mp hab1
    have hle1 : v + 1 ≤ v := (hp.pow_dvd_iff_le_factorization hb).mp hb1
    omega
  omega

private lemma factorization_lt_self {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    m.factorization p < m := by
  set v := m.factorization p
  have hle : p ^ v ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m p)
  calc v < 2 ^ v := Nat.lt_two_pow_self
    _ ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
    _ ≤ m := hle

theorem h1 :
    ∀ k B : ℕ, 2 ≤ B → k < B → ∃ M : ℕ, k + 1 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
      ∀ t p : ℕ, p.Prime → p ≤ B →
        let n := M * (t + 1) - 1
        (n.descFactorial (k+1)).factorization p ≤ n.centralBinom.factorization p := by
  intro k B hB hkB
  let E : ℕ := (k + 1) ^ 2 + 1
  let primes : Finset ℕ := (range (B + 1)).filter Nat.Prime
  let M : ℕ := ∏ q ∈ primes, q ^ E
  have hpow_dvd : ∀ p : ℕ, p.Prime → p ≤ B → p ^ E ∣ M := by
    intro p hp hpB
    exact Finset.dvd_prod_of_mem (fun q => q ^ E) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp hq).2.pos E
  have h2E_dvd : 2 ^ E ∣ M := hpow_dvd 2 Nat.prime_two hB
  have hk1_lt_M : k + 1 < M := by
    have h2E_le : 2 ^ E ≤ M := Nat.le_of_dvd hM_pos h2E_dvd
    have hE_lt : E < 2 ^ E := Nat.lt_two_pow_self
    have : k + 1 ≤ E := by dsimp [E]; nlinarith
    omega
  refine ⟨M, hk1_lt_M, ?_, ?_⟩
  · intro p hp hpM
    obtain ⟨q, hq_mem, hpqE⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpM
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq_mem).2
    have hq_le : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1)
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hpqE
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    omega
  · intro t p hp hpB
    dsimp only
    set n := M * (t + 1) - 1
    have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hn_ge : k + 1 ≤ n := by omega
    have hn_add : n + 1 = M * (t + 1) := by omega
    have hpE_dvd : p ^ E ∣ n + 1 := hn_add ▸ dvd_mul_of_dvd_left (hpow_dvd p hp hpB) (t + 1)
    have hcb_ge : E ≤ n.centralBinom.factorization p :=
      centralBinom_factorization_ge_of_pow_dvd hp (by omega) hpE_dvd
    have hdesc_eq : (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ range (k + 1), (n - i).factorization p := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
      · simp only [Finsupp.finsetSum_apply]
      · intro i hi
        have := Finset.mem_range.mp hi
        omega
    have hterm_le : ∀ i ∈ range (k + 1), (n - i).factorization p ≤ k + 1 := by
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hni_ne : n - i ≠ 0 := by omega
      have hi1_ne : i + 1 ≠ 0 := Nat.succ_ne_zero i
      have hsum_ab : (n - i) + (i + 1) = n + 1 := by omega
      have hlt_i1 : (i + 1).factorization p < i + 1 := factorization_lt_self hp hi1_ne
      have hlt_E : (i + 1).factorization p < E := by dsimp [E]; nlinarith
      rw [factorization_sub_eq_of_pow_dvd hp hni_ne hi1_ne (hsum_ab ▸ hpE_dvd) hlt_E]
      omega
    have hdesc_le : (n.descFactorial (k + 1)).factorization p ≤ (k + 1) ^ 2 := by
      rw [hdesc_eq]
      calc ∑ i ∈ range (k + 1), (n - i).factorization p
          ≤ ∑ _i ∈ range (k + 1), (k + 1) := Finset.sum_le_sum hterm_le
        _ = (k + 1) ^ 2 := by simp [sq]
    have : (k + 1) ^ 2 ≤ E := by dsimp [E]; omega
    omega

end Scratch39760H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 := Scratch39760H1.h1
