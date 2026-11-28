import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2
import Mathlib

/-!
# Pre-verified proof of PR #42312 H2 (`Erdos396.erdos_396.R1.H2.R1.H3.R2.H2`)
If `L ≤ n` and `(L! * ∏_{p ∈ (L/2, L], p prime} p) ∣ n + 1`, then `Nat.Coprime (n.choose L) L!`.
Credit: @DPS0340
-/

namespace Scratch42312H2

open Finset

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

private lemma factorial_eq_prod_range (m : ℕ) : m.factorial = ∏ i ∈ range m, (i + 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih, mul_comm]

private lemma factorial_eq_prod_Icc (m : ℕ) : m.factorial = ∏ x ∈ Icc 1 m, x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, ih]
    have hsub : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hsub, prod_insert hnot]

private lemma pow_succ_dvd_factorial_of_le_half {p L m : ℕ} (hp : p.Prime)
    (hp_half : p ≤ L / 2) (hm_pos : 0 < m) (hm_le : m ≤ L) :
    p ^ (m.factorization p + 1) ∣ L.factorial := by
  set k := m.factorization p
  have hp_pos : 0 < p := hp.pos
  have h2p_le : 2 * p ≤ L := by omega
  have hp_le : p ≤ L := by omega
  by_cases hk0 : k = 0
  · rw [hk0, zero_add, pow_one]
    exact Nat.dvd_factorial hp_pos hp_le
  · by_cases hk1 : k = 1
    · rw [hk1]
      have hne : p ≠ 2 * p := by omega
      have hsub : ({p, 2 * p} : Finset ℕ) ⊆ Icc 1 L := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_Icc.mpr ⟨hp_pos, hp_le⟩
        · exact mem_Icc.mpr ⟨by omega, h2p_le⟩
      have hdvd_prod : (∏ x ∈ ({p, 2 * p} : Finset ℕ), x) ∣ L.factorial := by
        rw [factorial_eq_prod_Icc]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rw [prod_pair hne] at hdvd_prod
      have hpow : p ^ (1 + 1) ∣ p * (2 * p) := ⟨2, by ring⟩
      exact dvd_trans hpow hdvd_prod
    · have hk2 : 2 ≤ k := by omega
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hpk_le : p ^ k ≤ L := le_trans (Nat.le_of_dvd hm_pos hpk_dvd) hm_le
      have hp_lt_pk : p < p ^ k := by
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
      have hne : p ≠ p ^ k := ne_of_lt hp_lt_pk
      have hsub : ({p, p ^ k} : Finset ℕ) ⊆ Icc 1 L := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_Icc.mpr ⟨hp_pos, hp_le⟩
        · exact mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp_pos, hpk_le⟩
      have hdvd_prod : (∏ x ∈ ({p, p ^ k} : Finset ℕ), x) ∣ L.factorial := by
        rw [factorial_eq_prod_Icc]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
      rw [prod_pair hne, show p * p ^ k = p ^ (k + 1) by rw [pow_succ, mul_comm]] at hdvd_prod
      exact hdvd_prod

theorem h2 :
    ∀ n L : ℕ, L ≤ n →
      (L.factorial * ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ n + 1 →
      Nat.Coprime (n.choose L) L.factorial := by
  intro n L hLn hdvd
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne1
  have hp_choose : p ∣ n.choose L := dvd_trans hpgcd (Nat.gcd_dvd_left _ _)
  have hp_fac : p ∣ L.factorial := dvd_trans hpgcd (Nat.gcd_dvd_right _ _)
  have hfac_ne : L.factorial ≠ 0 := (Nat.factorial_pos L).ne'
  have hch_ne : n.choose L ≠ 0 := (Nat.choose_pos hLn).ne'
  have hp_le_L : p ≤ L := hp.dvd_factorial.mp hp_fac
  set P := ∏ q ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, q
  have hP_ne : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero
  set E := (L.factorial * P).factorization p
  have hpE_dvd : p ^ E ∣ n + 1 := dvd_trans (Nat.ordProj_dvd (L.factorial * P) p) hdvd
  have hE_eq : E = L.factorial.factorization p + P.factorization p := by
    dsimp only [E]
    rw [Nat.factorization_mul hfac_ne hP_ne, Finsupp.add_apply]
  have hdesc_eq : (n.descFactorial L).factorization p = L.factorial.factorization p := by
    have h1 : (n.descFactorial L).factorization p = ∑ i ∈ range L, (n - i).factorization p := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
      · simp only [Finsupp.finsetSum_apply]
      · intro i hi
        have := Finset.mem_range.mp hi
        omega
    have h2 : L.factorial.factorization p = ∑ i ∈ range L, (i + 1).factorization p := by
      have hfac_prod : L.factorial = ∏ i ∈ range L, (i + 1) := factorial_eq_prod_range L
      rw [hfac_prod, Nat.factorization_prod]
      · simp only [Finsupp.finsetSum_apply]
      · intro i _
        exact Nat.succ_ne_zero i
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < L := Finset.mem_range.mp hi
    have hlt_E : (i + 1).factorization p < E := by
      by_cases hhalf : L / 2 < p
      · have hp_mem : p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hhalf, hp_le_L⟩, hp⟩
        have hp_dvd_P : p ∣ P := Finset.dvd_prod_of_mem _ hp_mem
        have hP_ge1 : 1 ≤ P.factorization p :=
          (hp.pow_dvd_iff_le_factorization hP_ne).mp (by simpa using hp_dvd_P)
        have hi1_dvd : i + 1 ∣ L.factorial := Nat.dvd_factorial (Nat.succ_pos i) hi_lt
        have hi1_le : (i + 1).factorization p ≤ L.factorial.factorization p :=
          (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero i) hfac_ne).mpr hi1_dvd p
        omega
      · have hdvd_f : p ^ ((i + 1).factorization p + 1) ∣ L.factorial :=
          pow_succ_dvd_factorial_of_le_half hp (by omega) (Nat.succ_pos i) hi_lt
        have hle_f : (i + 1).factorization p + 1 ≤ L.factorial.factorization p :=
          (hp.pow_dvd_iff_le_factorization hfac_ne).mp hdvd_f
        omega
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    exact factorization_sub_eq_of_pow_dvd hp (by omega) (Nat.succ_ne_zero i)
      (hsum ▸ hpE_dvd) hlt_E
  have hmul_fac : (n.descFactorial L).factorization p =
      L.factorial.factorization p + (n.choose L).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul hfac_ne hch_ne]
    simp
  have hch_ge1 : 1 ≤ (n.choose L).factorization p :=
    (hp.pow_dvd_iff_le_factorization hch_ne).mp (by simpa using hp_choose)
  omega

end Scratch42312H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H2 := Scratch42312H2.h2
